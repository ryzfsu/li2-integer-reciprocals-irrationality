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
def q11EdgeS000G038082P02U : Rat := ((595572723647326210709 : Rat) / 312772648958280205000)
def q11EdgeS000G038082P02LogArgument : Rat := ((355153681153356029581649254284872666282681 : Rat) / 97826729936379579405966631294842025000000)
def q11EdgeS000G038082P02AtanArgument : Rat := ((595572723647326210709 : Rat) / 21137928012500000000)
theorem q11EdgeS000G038082P02U_exact : q11EdgeS000G038082X - pinnedEdge 2 = q11EdgeS000G038082P02U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 32 - (16 : Int) * 312772648958280205000) * (312772648958280205000 : Int) = (595572723647326210709 : Int) * 312772648958280205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G038082X - pinnedEdge 2) = N3.frac (595572723647326210709) (312772648958280205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082P02U = N3.frac (595572723647326210709) (312772648958280205000) := rfl
  have hInt9 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (595572723647326210709 : Int) * 312772648958280205000 = (595572723647326210709 : Int) * 312772648958280205000 := rfl
  have hBridge12 : (q11EdgeS000G038082X - pinnedEdge 2) = q11EdgeS000G038082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082P02LogArgument_exact : q11EdgeS000G038082P02U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082P02LogArgument := by
  have hBridge1 : q11EdgeS000G038082P02U = N3.frac (595572723647326210709) (312772648958280205000) := rfl
  have hInt2 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595572723647326210709 : Int) * (595572723647326210709 : Int) * (97826729936379579405966631294842025000000 : Int) = (354706869152694397381493004284872666282681 : Int) * 312772648958280205000 * 312772648958280205000 := rfl
  have hBridge6 : (q11EdgeS000G038082P02U * q11EdgeS000G038082P02U) = N3.frac (354706869152694397381493004284872666282681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02U ^ 2) = (q11EdgeS000G038082P02U * q11EdgeS000G038082P02U) := pow_two q11EdgeS000G038082P02U
  have hBridge8 : (q11EdgeS000G038082P02U ^ 2) = N3.frac (354706869152694397381493004284872666282681) (97826729936379579405966631294842025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((354706869152694397381493004284872666282681 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 97826729936379579405966631294842025000000) * (97826729936379579405966631294842025000000 : Int) = (355153681153356029581649254284872666282681 : Int) * 97826729936379579405966631294842025000000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082P02U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (355153681153356029581649254284872666282681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082P02LogArgument = N3.frac (355153681153356029581649254284872666282681) (97826729936379579405966631294842025000000) := rfl
  have hInt23 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (355153681153356029581649254284872666282681 : Int) * 97826729936379579405966631294842025000000 = (355153681153356029581649254284872666282681 : Int) * 97826729936379579405966631294842025000000 := rfl
  have hBridge26 : ((q11EdgeS000G038082P02U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082P02AtanArgument_exact : q11EdgeS000G038082P02U / q11EdgeS000G038082Y = q11EdgeS000G038082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G038082P02U = N3.frac (595572723647326210709) (312772648958280205000) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (595572723647326210709 : Int) * 62554529791656041 * (21137928012500000000 : Int) = (595572723647326210709 : Int) * 312772648958280205000 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082P02U / q11EdgeS000G038082Y) = N3.frac (595572723647326210709) (21137928012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082P02AtanArgument = N3.frac (595572723647326210709) (21137928012500000000) := rfl
  have hInt10 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (595572723647326210709 : Int) * 21137928012500000000 = (595572723647326210709 : Int) * 21137928012500000000 := rfl
  have hBridge13 : (q11EdgeS000G038082P02U / q11EdgeS000G038082Y) = q11EdgeS000G038082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082P02LogK : Int := 2
def q11EdgeS000G038082P02LogDown : Rat := ((124740830781 : Rat) / 137438953472)
def q11EdgeS000G038082P02LogUp : Rat := ((997926646249 : Rat) / 1099511627776)
def q11EdgeS000G038082P02LogY : Rat := ((-12698122691 : Rat) / 262179784253)
theorem q11EdgeS000G038082P02LogK_exact : logRed q11EdgeS000G038082P02LogArgument = q11EdgeS000G038082P02LogK := by
  have hBridge1 : q11EdgeS000G038082P02LogArgument = N3.frac (355153681153356029581649254284872666282681) (97826729936379579405966631294842025000000) := rfl
  have hInt2 : (97826729936379579405966631294842025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (19927219202136613161867726361003068827721 : Int) * 355153681153356029581649254284872666282681 + (-72344493773749235697662571820319158579019 : Int) * 97826729936379579405966631294842025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082P02LogArgument.num = (355153681153356029581649254284872666282681 : Int) ∧ q11EdgeS000G038082P02LogArgument.den = (97826729936379579405966631294842025000000 : Nat) := N3.canonical hInt2 (19927219202136613161867726361003068827721) (-72344493773749235697662571820319158579019) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 355153681153356029581649254284872666282681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (355153681153356029581649254284872666282681 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 355153681153356029581649254284872666282681 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97826729936379579405966631294842025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97826729936379579405966631294842025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97826729936379579405966631294842025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391306919745518317623866525179368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (355153681153356029581649254284872666282681 : Int) * 1 * (391306919745518317623866525179368100000000 : Int) = (355153681153356029581649254284872666282681 : Int) * 97826729936379579405966631294842025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082P02LogArgument / pow2z (2 : Int)) = N3.frac (355153681153356029581649254284872666282681) (391306919745518317623866525179368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (391306919745518317623866525179368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391306919745518317623866525179368099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (355153681153356029581649254284872666282681 : Int) * 3 ≤ (4 : Int) * 391306919745518317623866525179368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499766635522005181750518337862854401151957 rfl
  have hBridge42 : (q11EdgeS000G038082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (391306919745518317623866525179368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391306919745518317623866525179368099999999 rfl
  have hInt45 : (2 : Int) * 391306919745518317623866525179368100000000 ≤ (355153681153356029581649254284872666282681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282847203969031453497214712495881798848043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G038082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G038082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 355153681153356029581649254284872666282681 : Int) - (Nat.log2 97826729936379579405966631294842025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G038082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G038082P02LogDown_exact : rdn (q11EdgeS000G038082P02LogArgument / pow2z q11EdgeS000G038082P02LogK) = q11EdgeS000G038082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G038082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P02LogArgument = N3.frac (355153681153356029581649254284872666282681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391306919745518317623866525179368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355153681153356029581649254284872666282681 : Int) * 1 * (391306919745518317623866525179368100000000 : Int) = (355153681153356029581649254284872666282681 : Int) * 97826729936379579405966631294842025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P02LogArgument / pow2z q11EdgeS000G038082P02LogK) = N3.frac (355153681153356029581649254284872666282681) (391306919745518317623866525179368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391306919745518317623866525179368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997926646248 : Int) * 391306919745518317623866525179368100000000 ≤ (355153681153356029581649254284872666282681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284596835747226082816633440483928467347456 rfl
  have hInt18 : (355153681153356029581649254284872666282681 : Int) * 1099511627776 < ((997926646248 : Int)+1) * 391306919745518317623866525179368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106710083998292234807233084695439632652543 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082P02LogArgument / pow2z q11EdgeS000G038082P02LogK)) = N3.frac (997926646248) 1099511627776 := root129_rdn_cert (997926646248 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P02LogDown = N3.frac (124740830781) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997926646248 : Int) * 137438953472 = (124740830781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082P02LogArgument / pow2z q11EdgeS000G038082P02LogK)) = q11EdgeS000G038082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P02LogUp_exact : rup (q11EdgeS000G038082P02LogArgument / pow2z q11EdgeS000G038082P02LogK) = q11EdgeS000G038082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G038082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P02LogArgument = N3.frac (355153681153356029581649254284872666282681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391306919745518317623866525179368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355153681153356029581649254284872666282681 : Int) * 1 * (391306919745518317623866525179368100000000 : Int) = (355153681153356029581649254284872666282681 : Int) * 97826729936379579405966631294842025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P02LogArgument / pow2z q11EdgeS000G038082P02LogK) = N3.frac (355153681153356029581649254284872666282681) (391306919745518317623866525179368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391306919745518317623866525179368100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997926646249 : Int)-1) * 391306919745518317623866525179368100000000 < (355153681153356029581649254284872666282681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284596835747226082816633440483928467347455 rfl
  have hInt18 : (355153681153356029581649254284872666282681 : Int) * 1099511627776 ≤ (997926646249 : Int) * 391306919745518317623866525179368100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106710083998292234807233084695439632652544 rfl
  have hBridge19 : (rup (q11EdgeS000G038082P02LogArgument / pow2z q11EdgeS000G038082P02LogK)) = N3.frac (997926646249) 1099511627776 := root129_rup_cert (997926646249 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P02LogUp = N3.frac (997926646249) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997926646249 : Int) * 1099511627776 = (997926646249 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082P02LogArgument / pow2z q11EdgeS000G038082P02LogK)) = q11EdgeS000G038082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P02LogY_exact : logCoordinate q11EdgeS000G038082P02LogDown = q11EdgeS000G038082P02LogY := by
  have hBridge1 : q11EdgeS000G038082P02LogDown = N3.frac (124740830781) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((124740830781 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-12698122691 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082P02LogDown - (1 : Rat)) = N3.frac (-12698122691) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((124740830781 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (262179784253 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082P02LogDown + (1 : Rat)) = N3.frac (262179784253) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12698122691 : Int) * 137438953472 * (262179784253 : Int) = (-12698122691 : Int) * 137438953472 * (262179784253 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082P02LogDown - (1 : Rat)) / (q11EdgeS000G038082P02LogDown + (1 : Rat))) = N3.frac (-12698122691) (262179784253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082P02LogDown = ((q11EdgeS000G038082P02LogDown - (1 : Rat)) / (q11EdgeS000G038082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082P02LogDown = N3.frac (-12698122691) (262179784253) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt23 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12698122691 : Int) * 262179784253 = (-12698122691 : Int) * 262179784253 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082P02LogDown = q11EdgeS000G038082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082P02LogH0 : Rat := ((5321513685158926727011566929174358144907491317894882229337754763501933347612767377418807980493674528140848066361734732 : Rat) / 5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785)
def q11EdgeS000G038082P02LogH1 : Rat := ((25821855073422081030341851190128205267119379688263995568738858873667841268975881246734584853187 : Rat) / 77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865)
def q11EdgeS000G038082P02LogH2 : Rat := ((225453425448222600223641230206359681039881375300913597084457267795480672 : Rat) / 1125378073990459627308787962771946579144446503732311541902535334844685985)
def q11EdgeS000G038082P02LogH3 : Rat := ((468624676725006911219601530816505214086433128095 : Rat) / 3274387257882732783487611742151587798840336088133)
def q11EdgeS000G038082P02LogH4 : Rat := ((757571812859327096181428 : Rat) / 6805085687824013050032891)
def q11EdgeS000G038082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P02LogP1 : Rat := ((161242319875689081481 : Rat) / 68738239270949626768009)
def q11EdgeS000G038082P02LogP2 : Rat := ((25999085718894038208784156303037457153361 : Rat) / 4724945538070321476894100638025379219105824081)
def q11EdgeS000G038082P02LogP3 : Rat := ((4192152895961372328583068418977342674063473829123587042007641 : Rat) / 324784436938083586524902730958714741455828716805861916854988552624729)
def q11EdgeS000G038082P02LogP4 : Rat := ((675952458218399927575492224884727647246503749004524671568978334607103909473596321 : Rat) / 22325110337730639740957646926434504874060364417879689251134089417438148782065544214119494561)
def q11EdgeS000G038082P02LogP5 : Rat := ((108992142488809600053799076178982703221204473653820546290890612892049221203172637572366135558270831401 : Rat) / 1534588776145279745699581015230252627250446297229180447260621991225598104278845461885482911960735595953683084299049)
def q11EdgeS000G038082P02LogP6 : Rat := ((17574145903117320606809039795363111331975489845879393590192229145920955329827245762762482693301359400006976421175902384881 : Rat) / 105484930477187994020696282165996481770645859600601365927246818481984964580000324842992267111533676172831782919395306960856990595102323441)
theorem q11EdgeS000G038082P02LogH6_exact : hsum (q11EdgeS000G038082P02LogY ^ 2) 6 0 = q11EdgeS000G038082P02LogH6 := by
  have hBridge1 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt2 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge6 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge8 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082P02LogH5_exact : hsum (q11EdgeS000G038082P02LogY ^ 2) 5 1 = q11EdgeS000G038082P02LogH5 := by
  have hBridge1 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt2 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge6 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge8 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (161242319875689081481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 68738239270949626768009 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH6)) = q11EdgeS000G038082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P02LogY ^ 2) 5 0 q11EdgeS000G038082P02LogH6 q11EdgeS000G038082P02LogH5 q11EdgeS000G038082P02LogH6_exact hBridge32
theorem q11EdgeS000G038082P02LogH4_exact : hsum (q11EdgeS000G038082P02LogY ^ 2) 4 2 = q11EdgeS000G038082P02LogH4 := by
  have hBridge1 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt2 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge6 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge8 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P02LogH4 = N3.frac (757571812859327096181428) (6805085687824013050032891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (756120631980445894448099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (161242319875689081481 : Int) * (1 : Int) * (756120631980445894448099 : Int) = (161242319875689081481 : Int) * 68738239270949626768009 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH5) = N3.frac (161242319875689081481) (756120631980445894448099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (756120631980445894448099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6805085687824013050032891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 756120631980445894448099 + (161242319875689081481 : Int) * 9) * (6805085687824013050032891 : Int) = (757571812859327096181428 : Int) * 9 * 756120631980445894448099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH5)) = N3.frac (757571812859327096181428) (6805085687824013050032891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6805085687824013050032891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6805085687824013050032891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (757571812859327096181428 : Int) * 6805085687824013050032891 = (757571812859327096181428 : Int) * 6805085687824013050032891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH5)) = q11EdgeS000G038082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P02LogY ^ 2) 4 1 q11EdgeS000G038082P02LogH5 q11EdgeS000G038082P02LogH4 q11EdgeS000G038082P02LogH5_exact hBridge32
theorem q11EdgeS000G038082P02LogH3_exact : hsum (q11EdgeS000G038082P02LogY ^ 2) 3 3 = q11EdgeS000G038082P02LogH3 := by
  have hBridge1 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt2 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge6 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge8 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P02LogH3 = N3.frac (468624676725006911219601530816505214086433128095) (3274387257882732783487611742151587798840336088133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P02LogH4 = N3.frac (757571812859327096181428) (6805085687824013050032891) := rfl
  have hInt19 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6805085687824013050032891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (467769608268961826212515963164512542691476584019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (161242319875689081481 : Int) * (757571812859327096181428 : Int) * (467769608268961826212515963164512542691476584019 : Int) = (122152636577869286726509664570381627850934868 : Int) * 68738239270949626768009 * 6805085687824013050032891 := rfl
  have hBridge23 : ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH4) = N3.frac (122152636577869286726509664570381627850934868) (467769608268961826212515963164512542691476584019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (467769608268961826212515963164512542691476584019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3274387257882732783487611742151587798840336088133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 467769608268961826212515963164512542691476584019 + (122152636577869286726509664570381627850934868 : Int) * 7) * (3274387257882732783487611742151587798840336088133 : Int) = (468624676725006911219601530816505214086433128095 : Int) * 7 * 467769608268961826212515963164512542691476584019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH4)) = N3.frac (468624676725006911219601530816505214086433128095) (3274387257882732783487611742151587798840336088133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3274387257882732783487611742151587798840336088133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3274387257882732783487611742151587798840336088133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (468624676725006911219601530816505214086433128095 : Int) * 3274387257882732783487611742151587798840336088133 = (468624676725006911219601530816505214086433128095 : Int) * 3274387257882732783487611742151587798840336088133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH4)) = q11EdgeS000G038082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P02LogY ^ 2) 3 2 q11EdgeS000G038082P02LogH4 q11EdgeS000G038082P02LogH3 q11EdgeS000G038082P02LogH4_exact hBridge32
theorem q11EdgeS000G038082P02LogH2_exact : hsum (q11EdgeS000G038082P02LogY ^ 2) 2 4 = q11EdgeS000G038082P02LogH2 := by
  have hBridge1 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt2 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge6 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge8 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P02LogH2 = N3.frac (225453425448222600223641230206359681039881375300913597084457267795480672) (1125378073990459627308787962771946579144446503732311541902535334844685985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P02LogH3 = N3.frac (468624676725006911219601530816505214086433128095) (3274387257882732783487611742151587798840336088133) := rfl
  have hInt19 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3274387257882732783487611742151587798840336088133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (225075614798091925461757592554389315828889300746462308380507066968937197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (161242319875689081481 : Int) * (468624676725006911219601530816505214086433128095 : Int) * (225075614798091925461757592554389315828889300746462308380507066968937197 : Int) = (75562130026134952376727530394073042198414910890257740790040165308695 : Int) * 68738239270949626768009 * 3274387257882732783487611742151587798840336088133 := rfl
  have hBridge23 : ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH3) = N3.frac (75562130026134952376727530394073042198414910890257740790040165308695) (225075614798091925461757592554389315828889300746462308380507066968937197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (225075614798091925461757592554389315828889300746462308380507066968937197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1125378073990459627308787962771946579144446503732311541902535334844685985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 225075614798091925461757592554389315828889300746462308380507066968937197 + (75562130026134952376727530394073042198414910890257740790040165308695 : Int) * 5) * (1125378073990459627308787962771946579144446503732311541902535334844685985 : Int) = (225453425448222600223641230206359681039881375300913597084457267795480672 : Int) * 5 * 225075614798091925461757592554389315828889300746462308380507066968937197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH3)) = N3.frac (225453425448222600223641230206359681039881375300913597084457267795480672) (1125378073990459627308787962771946579144446503732311541902535334844685985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1125378073990459627308787962771946579144446503732311541902535334844685985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1125378073990459627308787962771946579144446503732311541902535334844685985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (225453425448222600223641230206359681039881375300913597084457267795480672 : Int) * 1125378073990459627308787962771946579144446503732311541902535334844685985 = (225453425448222600223641230206359681039881375300913597084457267795480672 : Int) * 1125378073990459627308787962771946579144446503732311541902535334844685985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH3)) = q11EdgeS000G038082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P02LogY ^ 2) 2 3 q11EdgeS000G038082P02LogH3 q11EdgeS000G038082P02LogH2 q11EdgeS000G038082P02LogH3_exact hBridge32
theorem q11EdgeS000G038082P02LogH1_exact : hsum (q11EdgeS000G038082P02LogY ^ 2) 1 5 = q11EdgeS000G038082P02LogH1 := by
  have hBridge1 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt2 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge6 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge8 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P02LogH1 = N3.frac (25821855073422081030341851190128205267119379688263995568738858873667841268975881246734584853187) (77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P02LogH2 = N3.frac (225453425448222600223641230206359681039881375300913597084457267795480672) (1125378073990459627308787962771946579144446503732311541902535334844685985) := rfl
  have hInt19 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1125378073990459627308787962771946579144446503732311541902535334844685985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (161242319875689081481 : Int) * (225453425448222600223641230206359681039881375300913597084457267795480672 : Int) * (77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865 : Int) = (36352633343192129535768990096352137579658785612954483678985596526779425690177679426568635232 : Int) * 68738239270949626768009 * 1125378073990459627308787962771946579144446503732311541902535334844685985 := rfl
  have hBridge23 : ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH2) = N3.frac (36352633343192129535768990096352137579658785612954483678985596526779425690177679426568635232) (77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865 + (36352633343192129535768990096352137579658785612954483678985596526779425690177679426568635232 : Int) * 3) * (77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865 : Int) = (25821855073422081030341851190128205267119379688263995568738858873667841268975881246734584853187 : Int) * 3 * 77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH2)) = N3.frac (25821855073422081030341851190128205267119379688263995568738858873667841268975881246734584853187) (77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25821855073422081030341851190128205267119379688263995568738858873667841268975881246734584853187 : Int) * 77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865 = (25821855073422081030341851190128205267119379688263995568738858873667841268975881246734584853187 : Int) * 77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH2)) = q11EdgeS000G038082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P02LogY ^ 2) 1 4 q11EdgeS000G038082P02LogH2 q11EdgeS000G038082P02LogH1 q11EdgeS000G038082P02LogH2_exact hBridge32
theorem q11EdgeS000G038082P02LogH0_exact : hsum (q11EdgeS000G038082P02LogY ^ 2) 0 6 = q11EdgeS000G038082P02LogH0 := by
  have hBridge1 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt2 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge6 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge8 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P02LogH0 = N3.frac (5321513685158926727011566929174358144907491317894882229337754763501933347612767377418807980493674528140848066361734732) (5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P02LogH1 = N3.frac (25821855073422081030341851190128205267119379688263995568738858873667841268975881246734584853187) (77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865) := rfl
  have hInt19 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (161242319875689081481 : Int) * (25821855073422081030341851190128205267119379688263995568738858873667841268975881246734584853187 : Int) * (5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785 : Int) = (4163575815532408162518711401532791484694897995771979579699563905235916286567851985609690549725688161336179265529947 : Int) * 68738239270949626768009 * 77356507320236666702418246600095559388619162707953123255179619831423185529857110701924048653865 := rfl
  have hBridge23 : ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH1) = N3.frac (4163575815532408162518711401532791484694897995771979579699563905235916286567851985609690549725688161336179265529947) (5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785 + (4163575815532408162518711401532791484694897995771979579699563905235916286567851985609690549725688161336179265529947 : Int) * 1) * (5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785 : Int) = (5321513685158926727011566929174358144907491317894882229337754763501933347612767377418807980493674528140848066361734732 : Int) * 1 * 5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH1)) = N3.frac (5321513685158926727011566929174358144907491317894882229337754763501933347612767377418807980493674528140848066361734732) (5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5321513685158926727011566929174358144907491317894882229337754763501933347612767377418807980493674528140848066361734732 : Int) * 5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785 = (5321513685158926727011566929174358144907491317894882229337754763501933347612767377418807980493674528140848066361734732 : Int) * 5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P02LogY ^ 2) * q11EdgeS000G038082P02LogH1)) = q11EdgeS000G038082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P02LogY ^ 2) 0 5 q11EdgeS000G038082P02LogH1 q11EdgeS000G038082P02LogH0 q11EdgeS000G038082P02LogH1_exact hBridge32
theorem q11EdgeS000G038082P02LogP0_exact : (q11EdgeS000G038082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P02LogP0 := by
  have hBridge1 : q11EdgeS000G038082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082P02LogP1_exact : (q11EdgeS000G038082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P02LogP1 := by
  have hBridge1 : q11EdgeS000G038082P02LogP1 = N3.frac (161242319875689081481) (68738239270949626768009) := rfl
  have hBridge2 : q11EdgeS000G038082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt4 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge8 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge10 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (161242319875689081481 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 1 * 68738239270949626768009 := rfl
  have hBridge15 : (q11EdgeS000G038082P02LogP0 * (q11EdgeS000G038082P02LogY ^ 2)) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (161242319875689081481 : Int) * 68738239270949626768009 = (161242319875689081481 : Int) * 68738239270949626768009 := rfl
  have hBridge19 : (q11EdgeS000G038082P02LogP0 * (q11EdgeS000G038082P02LogY ^ 2)) = q11EdgeS000G038082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P02LogY ^ 2) 0 q11EdgeS000G038082P02LogP0 q11EdgeS000G038082P02LogP1 q11EdgeS000G038082P02LogP0_exact hBridge19
theorem q11EdgeS000G038082P02LogP2_exact : (q11EdgeS000G038082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P02LogP2 := by
  have hBridge1 : q11EdgeS000G038082P02LogP2 = N3.frac (25999085718894038208784156303037457153361) (4724945538070321476894100638025379219105824081) := rfl
  have hBridge2 : q11EdgeS000G038082P02LogP1 = N3.frac (161242319875689081481) (68738239270949626768009) := rfl
  have hBridge3 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt4 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge8 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge10 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge9.trans hBridge8
  have hInt11 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4724945538070321476894100638025379219105824081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (161242319875689081481 : Int) * (161242319875689081481 : Int) * (4724945538070321476894100638025379219105824081 : Int) = (25999085718894038208784156303037457153361 : Int) * 68738239270949626768009 * 68738239270949626768009 := rfl
  have hBridge15 : (q11EdgeS000G038082P02LogP1 * (q11EdgeS000G038082P02LogY ^ 2)) = N3.frac (25999085718894038208784156303037457153361) (4724945538070321476894100638025379219105824081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4724945538070321476894100638025379219105824081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4724945538070321476894100638025379219105824081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25999085718894038208784156303037457153361 : Int) * 4724945538070321476894100638025379219105824081 = (25999085718894038208784156303037457153361 : Int) * 4724945538070321476894100638025379219105824081 := rfl
  have hBridge19 : (q11EdgeS000G038082P02LogP1 * (q11EdgeS000G038082P02LogY ^ 2)) = q11EdgeS000G038082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P02LogY ^ 2) 1 q11EdgeS000G038082P02LogP1 q11EdgeS000G038082P02LogP2 q11EdgeS000G038082P02LogP1_exact hBridge19
theorem q11EdgeS000G038082P02LogP3_exact : (q11EdgeS000G038082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P02LogP3 := by
  have hBridge1 : q11EdgeS000G038082P02LogP3 = N3.frac (4192152895961372328583068418977342674063473829123587042007641) (324784436938083586524902730958714741455828716805861916854988552624729) := rfl
  have hBridge2 : q11EdgeS000G038082P02LogP2 = N3.frac (25999085718894038208784156303037457153361) (4724945538070321476894100638025379219105824081) := rfl
  have hBridge3 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt4 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge8 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge10 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge9.trans hBridge8
  have hInt11 : (4724945538070321476894100638025379219105824081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (324784436938083586524902730958714741455828716805861916854988552624729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25999085718894038208784156303037457153361 : Int) * (161242319875689081481 : Int) * (324784436938083586524902730958714741455828716805861916854988552624729 : Int) = (4192152895961372328583068418977342674063473829123587042007641 : Int) * 4724945538070321476894100638025379219105824081 * 68738239270949626768009 := rfl
  have hBridge15 : (q11EdgeS000G038082P02LogP2 * (q11EdgeS000G038082P02LogY ^ 2)) = N3.frac (4192152895961372328583068418977342674063473829123587042007641) (324784436938083586524902730958714741455828716805861916854988552624729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (324784436938083586524902730958714741455828716805861916854988552624729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (324784436938083586524902730958714741455828716805861916854988552624729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4192152895961372328583068418977342674063473829123587042007641 : Int) * 324784436938083586524902730958714741455828716805861916854988552624729 = (4192152895961372328583068418977342674063473829123587042007641 : Int) * 324784436938083586524902730958714741455828716805861916854988552624729 := rfl
  have hBridge19 : (q11EdgeS000G038082P02LogP2 * (q11EdgeS000G038082P02LogY ^ 2)) = q11EdgeS000G038082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P02LogY ^ 2) 2 q11EdgeS000G038082P02LogP2 q11EdgeS000G038082P02LogP3 q11EdgeS000G038082P02LogP2_exact hBridge19
theorem q11EdgeS000G038082P02LogP4_exact : (q11EdgeS000G038082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P02LogP4 := by
  have hBridge1 : q11EdgeS000G038082P02LogP4 = N3.frac (675952458218399927575492224884727647246503749004524671568978334607103909473596321) (22325110337730639740957646926434504874060364417879689251134089417438148782065544214119494561) := rfl
  have hBridge2 : q11EdgeS000G038082P02LogP3 = N3.frac (4192152895961372328583068418977342674063473829123587042007641) (324784436938083586524902730958714741455828716805861916854988552624729) := rfl
  have hBridge3 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt4 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge8 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge10 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge9.trans hBridge8
  have hInt11 : (324784436938083586524902730958714741455828716805861916854988552624729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22325110337730639740957646926434504874060364417879689251134089417438148782065544214119494561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4192152895961372328583068418977342674063473829123587042007641 : Int) * (161242319875689081481 : Int) * (22325110337730639740957646926434504874060364417879689251134089417438148782065544214119494561 : Int) = (675952458218399927575492224884727647246503749004524671568978334607103909473596321 : Int) * 324784436938083586524902730958714741455828716805861916854988552624729 * 68738239270949626768009 := rfl
  have hBridge15 : (q11EdgeS000G038082P02LogP3 * (q11EdgeS000G038082P02LogY ^ 2)) = N3.frac (675952458218399927575492224884727647246503749004524671568978334607103909473596321) (22325110337730639740957646926434504874060364417879689251134089417438148782065544214119494561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22325110337730639740957646926434504874060364417879689251134089417438148782065544214119494561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22325110337730639740957646926434504874060364417879689251134089417438148782065544214119494561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (675952458218399927575492224884727647246503749004524671568978334607103909473596321 : Int) * 22325110337730639740957646926434504874060364417879689251134089417438148782065544214119494561 = (675952458218399927575492224884727647246503749004524671568978334607103909473596321 : Int) * 22325110337730639740957646926434504874060364417879689251134089417438148782065544214119494561 := rfl
  have hBridge19 : (q11EdgeS000G038082P02LogP3 * (q11EdgeS000G038082P02LogY ^ 2)) = q11EdgeS000G038082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P02LogY ^ 2) 3 q11EdgeS000G038082P02LogP3 q11EdgeS000G038082P02LogP4 q11EdgeS000G038082P02LogP3_exact hBridge19
theorem q11EdgeS000G038082P02LogP5_exact : (q11EdgeS000G038082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P02LogP5 := by
  have hBridge1 : q11EdgeS000G038082P02LogP5 = N3.frac (108992142488809600053799076178982703221204473653820546290890612892049221203172637572366135558270831401) (1534588776145279745699581015230252627250446297229180447260621991225598104278845461885482911960735595953683084299049) := rfl
  have hBridge2 : q11EdgeS000G038082P02LogP4 = N3.frac (675952458218399927575492224884727647246503749004524671568978334607103909473596321) (22325110337730639740957646926434504874060364417879689251134089417438148782065544214119494561) := rfl
  have hBridge3 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt4 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge8 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge10 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge9.trans hBridge8
  have hInt11 : (22325110337730639740957646926434504874060364417879689251134089417438148782065544214119494561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1534588776145279745699581015230252627250446297229180447260621991225598104278845461885482911960735595953683084299049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (675952458218399927575492224884727647246503749004524671568978334607103909473596321 : Int) * (161242319875689081481 : Int) * (1534588776145279745699581015230252627250446297229180447260621991225598104278845461885482911960735595953683084299049 : Int) = (108992142488809600053799076178982703221204473653820546290890612892049221203172637572366135558270831401 : Int) * 22325110337730639740957646926434504874060364417879689251134089417438148782065544214119494561 * 68738239270949626768009 := rfl
  have hBridge15 : (q11EdgeS000G038082P02LogP4 * (q11EdgeS000G038082P02LogY ^ 2)) = N3.frac (108992142488809600053799076178982703221204473653820546290890612892049221203172637572366135558270831401) (1534588776145279745699581015230252627250446297229180447260621991225598104278845461885482911960735595953683084299049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1534588776145279745699581015230252627250446297229180447260621991225598104278845461885482911960735595953683084299049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1534588776145279745699581015230252627250446297229180447260621991225598104278845461885482911960735595953683084299049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108992142488809600053799076178982703221204473653820546290890612892049221203172637572366135558270831401 : Int) * 1534588776145279745699581015230252627250446297229180447260621991225598104278845461885482911960735595953683084299049 = (108992142488809600053799076178982703221204473653820546290890612892049221203172637572366135558270831401 : Int) * 1534588776145279745699581015230252627250446297229180447260621991225598104278845461885482911960735595953683084299049 := rfl
  have hBridge19 : (q11EdgeS000G038082P02LogP4 * (q11EdgeS000G038082P02LogY ^ 2)) = q11EdgeS000G038082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P02LogY ^ 2) 4 q11EdgeS000G038082P02LogP4 q11EdgeS000G038082P02LogP5 q11EdgeS000G038082P02LogP4_exact hBridge19
theorem q11EdgeS000G038082P02LogP6_exact : (q11EdgeS000G038082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P02LogP6 := by
  have hBridge1 : q11EdgeS000G038082P02LogP6 = N3.frac (17574145903117320606809039795363111331975489845879393590192229145920955329827245762762482693301359400006976421175902384881) (105484930477187994020696282165996481770645859600601365927246818481984964580000324842992267111533676172831782919395306960856990595102323441) := rfl
  have hBridge2 : q11EdgeS000G038082P02LogP5 = N3.frac (108992142488809600053799076178982703221204473653820546290890612892049221203172637572366135558270831401) (1534588776145279745699581015230252627250446297229180447260621991225598104278845461885482911960735595953683084299049) := rfl
  have hBridge3 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hInt4 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge8 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge10 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge9.trans hBridge8
  have hInt11 : (1534588776145279745699581015230252627250446297229180447260621991225598104278845461885482911960735595953683084299049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (105484930477187994020696282165996481770645859600601365927246818481984964580000324842992267111533676172831782919395306960856990595102323441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108992142488809600053799076178982703221204473653820546290890612892049221203172637572366135558270831401 : Int) * (161242319875689081481 : Int) * (105484930477187994020696282165996481770645859600601365927246818481984964580000324842992267111533676172831782919395306960856990595102323441 : Int) = (17574145903117320606809039795363111331975489845879393590192229145920955329827245762762482693301359400006976421175902384881 : Int) * 1534588776145279745699581015230252627250446297229180447260621991225598104278845461885482911960735595953683084299049 * 68738239270949626768009 := rfl
  have hBridge15 : (q11EdgeS000G038082P02LogP5 * (q11EdgeS000G038082P02LogY ^ 2)) = N3.frac (17574145903117320606809039795363111331975489845879393590192229145920955329827245762762482693301359400006976421175902384881) (105484930477187994020696282165996481770645859600601365927246818481984964580000324842992267111533676172831782919395306960856990595102323441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105484930477187994020696282165996481770645859600601365927246818481984964580000324842992267111533676172831782919395306960856990595102323441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (105484930477187994020696282165996481770645859600601365927246818481984964580000324842992267111533676172831782919395306960856990595102323441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17574145903117320606809039795363111331975489845879393590192229145920955329827245762762482693301359400006976421175902384881 : Int) * 105484930477187994020696282165996481770645859600601365927246818481984964580000324842992267111533676172831782919395306960856990595102323441 = (17574145903117320606809039795363111331975489845879393590192229145920955329827245762762482693301359400006976421175902384881 : Int) * 105484930477187994020696282165996481770645859600601365927246818481984964580000324842992267111533676172831782919395306960856990595102323441 := rfl
  have hBridge19 : (q11EdgeS000G038082P02LogP5 * (q11EdgeS000G038082P02LogY ^ 2)) = q11EdgeS000G038082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P02LogY ^ 2) 5 q11EdgeS000G038082P02LogP5 q11EdgeS000G038082P02LogP6 q11EdgeS000G038082P02LogP5_exact hBridge19
def q11EdgeS000G038082P02LogPositive : QI := ⟨((354414584827 : Rat) / 274877906944), ((708829169655 : Rat) / 549755813888)⟩
theorem q11EdgeS000G038082P02LogPositive_exact : logPos q11EdgeS000G038082P02LogArgument q11EdgeS000G038082P02LogK = q11EdgeS000G038082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082P02LogArgument q11EdgeS000G038082P02LogK q11EdgeS000G038082P02LogDown q11EdgeS000G038082P02LogUp q11EdgeS000G038082P02LogY q11EdgeS000G038082P02LogH0 q11EdgeS000G038082P02LogP6 q11EdgeS000G038082P02LogPositive
    q11EdgeS000G038082P02LogDown_exact q11EdgeS000G038082P02LogUp_exact q11EdgeS000G038082P02LogY_exact q11EdgeS000G038082P02LogH0_exact q11EdgeS000G038082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P02LogDown = N3.frac (124740830781) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G038082P02LogUp = N3.frac (997926646249) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082P02LogY = N3.frac (-12698122691) (262179784253) := rfl
  have hBridge7 : q11EdgeS000G038082P02LogH0 = N3.frac (5321513685158926727011566929174358144907491317894882229337754763501933347612767377418807980493674528140848066361734732) (5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785) := rfl
  have hBridge8 : q11EdgeS000G038082P02LogP6 = N3.frac (17574145903117320606809039795363111331975489845879393590192229145920955329827245762762482693301359400006976421175902384881) (105484930477187994020696282165996481770645859600601365927246818481984964580000324842992267111533676172831782919395306960856990595102323441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (124740830781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124740830780 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (262179784253 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 262179784252 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12698122691 : Int) * 1 < (0 : Int) * 262179784253 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12698122690 rfl
  have hBridge16 : q11EdgeS000G038082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G038082P02LogY) = N3.frac (12698122691) (262179784253) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12698122691) (262179784253))
  have hInt18 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12698122691 : Int) * (5321513685158926727011566929174358144907491317894882229337754763501933347612767377418807980493674528140848066361734732 : Int) * (1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605 : Int) = (-67573233675983597413471940642814107055210481599646498389126409665417238463691272116506326627278613907754020875451417614532003812 : Int) * 262179784253 * 5317350109343394318849048217772825353422796419899110249758055199596697431326199525433198289943948839979511887096204785 := rfl
  have hBridge22 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogH0) = N3.frac (-67573233675983597413471940642814107055210481599646498389126409665417238463691272116506326627278613907754020875451417614532003812) (1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-67573233675983597413471940642814107055210481599646498389126409665417238463691272116506326627278613907754020875451417614532003812 : Int) * (1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605 : Int) = (-135146467351967194826943881285628214110420963199292996778252819330834476927382544233012653254557227815508041750902835229064007624 : Int) * 1 * 1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogH0)) = N3.frac (-135146467351967194826943881285628214110420963199292996778252819330834476927382544233012653254557227815508041750902835229064007624) (1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (105484930477187994020696282165996481770645859600601365927246818481984964580000324842992267111533676172831782919395306960856990595102323441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27656016314451852610468005275120169123384978898553394867862676163887470980774331926005628690249246706937003585868392068218194910210777238220404574573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12698122691 : Int) * (17574145903117320606809039795363111331975489845879393590192229145920955329827245762762482693301359400006976421175902384881 : Int) * (27656016314451852610468005275120169123384978898553394867862676163887470980774331926005628690249246706937003585868392068218194910210777238220404574573 : Int) = (223158660867318736432443757329422320588917201467801220596939899969690432966076738530167884331304785498374732852035698975858441434771 : Int) * 262179784253 * 105484930477187994020696282165996481770645859600601365927246818481984964580000324842992267111533676172831782919395306960856990595102323441 := rfl
  have hBridge32 : ((-q11EdgeS000G038082P02LogY) * q11EdgeS000G038082P02LogP6) = N3.frac (223158660867318736432443757329422320588917201467801220596939899969690432966076738530167884331304785498374732852035698975858441434771) (27656016314451852610468005275120169123384978898553394867862676163887470980774331926005628690249246706937003585868392068218194910210777238220404574573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (262179784253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12698122691 : Int) * (-12698122691 : Int) * (68738239270949626768009 : Int) = (161242319875689081481 : Int) * 262179784253 * 262179784253 := rfl
  have hBridge37 : (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) = N3.frac (161242319875689081481) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G038082P02LogY ^ 2) = (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogY) := pow_two q11EdgeS000G038082P02LogY
  have hBridge39 : (q11EdgeS000G038082P02LogY ^ 2) = N3.frac (161242319875689081481) (68738239270949626768009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 68738239270949626768009 - (161242319875689081481 : Int) * 1) * (68738239270949626768009 : Int) = (68576996951073937686528 : Int) * 1 * 68738239270949626768009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G038082P02LogY ^ 2)) = N3.frac (68576996951073937686528) (68738239270949626768009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (27656016314451852610468005275120169123384978898553394867862676163887470980774331926005628690249246706937003585868392068218194910210777238220404574573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (68738239270949626768009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (27591142377086588534725615889079468332998120067154370879825100814569289040468129557329937859038466301294211048072313417466516871742197797113735151616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (68576996951073937686528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (223158660867318736432443757329422320588917201467801220596939899969690432966076738530167884331304785498374732852035698975858441434771 : Int) * 68738239270949626768009 * (27591142377086588534725615889079468332998120067154370879825100814569289040468129557329937859038466301294211048072313417466516871742197797113735151616 : Int) = (223158660867318736432443757329422320588917201467801220596939899969690432966076738530167884331304785498374732852035698975858441434771 : Int) * 27656016314451852610468005275120169123384978898553394867862676163887470980774331926005628690249246706937003585868392068218194910210777238220404574573 * (68576996951073937686528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G038082P02LogY) * q11EdgeS000G038082P02LogP6) / ((1 : Rat) - (q11EdgeS000G038082P02LogY ^ 2))) = N3.frac (223158660867318736432443757329422320588917201467801220596939899969690432966076738530167884331304785498374732852035698975858441434771) (27591142377086588534725615889079468332998120067154370879825100814569289040468129557329937859038466301294211048072313417466516871742197797113735151616) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (27591142377086588534725615889079468332998120067154370879825100814569289040468129557329937859038466301294211048072313417466516871742197797113735151616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13795571188543294267362807944539734166499060033577185439912550407284644520234064778664968929519233150647105524036156708733258435871098898556867575808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (223158660867318736432443757329422320588917201467801220596939899969690432966076738530167884331304785498374732852035698975858441434771 : Int) * (13795571188543294267362807944539734166499060033577185439912550407284644520234064778664968929519233150647105524036156708733258435871098898556867575808 : Int) = (223158660867318736432443757329422320588917201467801220596939899969690432966076738530167884331304785498374732852035698975858441434771 : Int) * 1 * 27591142377086588534725615889079468332998120067154370879825100814569289040468129557329937859038466301294211048072313417466516871742197797113735151616 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G038082P02LogY) * q11EdgeS000G038082P02LogP6) / ((1 : Rat) - (q11EdgeS000G038082P02LogY ^ 2)))) = N3.frac (223158660867318736432443757329422320588917201467801220596939899969690432966076738530167884331304785498374732852035698975858441434771) (13795571188543294267362807944539734166499060033577185439912550407284644520234064778664968929519233150647105524036156708733258435871098898556867575808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G038082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G038082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G038082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G038082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((997926646249 : Int) * 137438953472 - (124740830781 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G038082P02LogUp - q11EdgeS000G038082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997926646248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (124740830781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (997926646248 : Int) = (1 : Int) * 1099511627776 * (124740830781 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G038082P02LogUp - q11EdgeS000G038082P02LogDown) / q11EdgeS000G038082P02LogDown) = N3.frac (1) (997926646248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13795571188543294267362807944539734166499060033577185439912550407284644520234064778664968929519233150647105524036156708733258435871098898556867575808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (108393773624268740672136348135669339879635471692392171313598610342950778373267651832367613017651117612227257688855516997189887710415777060089673809920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-135146467351967194826943881285628214110420963199292996778252819330834476927382544233012653254557227815508041750902835229064007624 : Int) * 13795571188543294267362807944539734166499060033577185439912550407284644520234064778664968929519233150647105524036156708733258435871098898556867575808 - (223158660867318736432443757329422320588917201467801220596939899969690432966076738530167884331304785498374732852035698975858441434771 : Int) * 1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605) * (108393773624268740672136348135669339879635471692392171313598610342950778373267651832367613017651117612227257688855516997189887710415777060089673809920 : Int) = (-10507867210367652298330283068919194507832081959260237526268992897740662916339585977905151326382118862321926073591233166151607587431332910196768545411 : Int) * 1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605 * 13795571188543294267362807944539734166499060033577185439912550407284644520234064778664968929519233150647105524036156708733258435871098898556867575808 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P02LogY) * q11EdgeS000G038082P02LogP6) / ((1 : Rat) - (q11EdgeS000G038082P02LogY ^ 2))))) = N3.frac (-10507867210367652298330283068919194507832081959260237526268992897740662916339585977905151326382118862321926073591233166151607587431332910196768545411) (108393773624268740672136348135669339879635471692392171313598610342950778373267651832367613017651117612227257688855516997189887710415777060089673809920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G038082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (108393773624268740672136348135669339879635471692392171313598610342950778373267651832367613017651117612227257688855516997189887710415777060089673809920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10337235796381830279554018796507772434199855012168137675628529581351354443861737426029931356206046830389714974294234943121899386445596414574592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10507867210367652298330283068919194507832081959260237526268992897740662916339585977905151326382118862321926073591233166151607587431332910196768545411 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 108393773624268740672136348135669339879635471692392171313598610342950778373267651832367613017651117612227257688855516997189887710415777060089673809920) * (10337235796381830279554018796507772434199855012168137675628529581351354443861737426029931356206046830389714974294234943121899386445596414574592000000000000000000000 : Int) = (13328343386217311119231202363452564831419873288197319788156233782456641894968120068530123758307879076473439461384268280043798365569053732895605403021012693188143853 : Int) * 108393773624268740672136348135669339879635471692392171313598610342950778373267651832367613017651117612227257688855516997189887710415777060089673809920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P02LogY) * q11EdgeS000G038082P02LogP6) / ((1 : Rat) - (q11EdgeS000G038082P02LogY ^ 2))))) + ((q11EdgeS000G038082P02LogK : Rat) * L2.lo)) = N3.frac (13328343386217311119231202363452564831419873288197319788156233782456641894968120068530123758307879076473439461384268280043798365569053732895605403021012693188143853) (10337235796381830279554018796507772434199855012168137675628529581351354443861737426029931356206046830389714974294234943121899386445596414574592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13795571188543294267362807944539734166499060033577185439912550407284644520234064778664968929519233150647105524036156708733258435871098898556867575808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (252918805123293728234984812316561793052482767282248399731730090800218482870957854275524430374519274428530267940662872993443071324303479806875905556480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-135146467351967194826943881285628214110420963199292996778252819330834476927382544233012653254557227815508041750902835229064007624 : Int) * 13795571188543294267362807944539734166499060033577185439912550407284644520234064778664968929519233150647105524036156708733258435871098898556867575808 + (223158660867318736432443757329422320588917201467801220596939899969690432966076738530167884331304785498374732852035698975858441434771 : Int) * 1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605) * (252918805123293728234984812316561793052482767282248399731730090800218482870957854275524430374519274428530267940662872993443071324303479806875905556480 : Int) = (-24518356824191180513619762025791117995337089159455465967663596275350124916996035059796144338744531239262068690537409113946879796030814342316273997689 : Int) * 1394101704465317082006549353010073511326637240461089521308227857679126985156422275244506914021273046328698047499131865186406250605 * 13795571188543294267362807944539734166499060033577185439912550407284644520234064778664968929519233150647105524036156708733258435871098898556867575808 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P02LogY) * q11EdgeS000G038082P02LogP6) / ((1 : Rat) - (q11EdgeS000G038082P02LogY ^ 2))))) = N3.frac (-24518356824191180513619762025791117995337089159455465967663596275350124916996035059796144338744531239262068690537409113946879796030814342316273997689) (252918805123293728234984812316561793052482767282248399731730090800218482870957854275524430374519274428530267940662872993443071324303479806875905556480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (252918805123293728234984812316561793052482767282248399731730090800218482870957854275524430374519274428530267940662872993443071324303479806875905556480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997926646248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (758756415369881184704954436949685379157448301846745199195190272400655448612873562826573291123557823285590803821988618980329213972910439420627716669440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24518356824191180513619762025791117995337089159455465967663596275350124916996035059796144338744531239262068690537409113946879796030814342316273997689 : Int) * 997926646248 + (1 : Int) * 252918805123293728234984812316561793052482767282248399731730090800218482870957854275524430374519274428530267940662872993443071324303479806875905556480) * (758756415369881184704954436949685379157448301846745199195190272400655448612873562826573291123557823285590803821988618980329213972910439420627716669440 : Int) = (-73555070471813208686513077311216112141060381778086551233602081847695183159312169577727745890323616879771316981800411344346312283410907053600446727787 : Int) * 252918805123293728234984812316561793052482767282248399731730090800218482870957854275524430374519274428530267940662872993443071324303479806875905556480 * 997926646248 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P02LogY) * q11EdgeS000G038082P02LogP6) / ((1 : Rat) - (q11EdgeS000G038082P02LogY ^ 2))))) + ((q11EdgeS000G038082P02LogUp - q11EdgeS000G038082P02LogDown) / q11EdgeS000G038082P02LogDown)) = N3.frac (-73555070471813208686513077311216112141060381778086551233602081847695183159312169577727745890323616879771316981800411344346312283410907053600446727787) (758756415369881184704954436949685379157448301846745199195190272400655448612873562826573291123557823285590803821988618980329213972910439420627716669440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G038082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (758756415369881184704954436949685379157448301846745199195190272400655448612873562826573291123557823285590803821988618980329213972910439420627716669440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (72360650574672811956878131575554407039398985085176963729399707069459481107032161982209519493442327812728004820059644601853295705119174902022144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-73555070471813208686513077311216112141060381778086551233602081847695183159312169577727745890323616879771316981800411344346312283410907053600446727787 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 758756415369881184704954436949685379157448301846745199195190272400655448612873562826573291123557823285590803821988618980329213972910439420627716669440) * (72360650574672811956878131575554407039398985085176963729399707069459481107032161982209519493442327812728004820059644601853295705119174902022144000000000000000000000 : Int) = (93298403703593691167301638075268991015447507336022374897155335871440014731361552776426566866967958928736709602529360884318402908754151024577098340368949821749957509 : Int) * 758756415369881184704954436949685379157448301846745199195190272400655448612873562826573291123557823285590803821988618980329213972910439420627716669440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P02LogY) * q11EdgeS000G038082P02LogP6) / ((1 : Rat) - (q11EdgeS000G038082P02LogY ^ 2))))) + ((q11EdgeS000G038082P02LogUp - q11EdgeS000G038082P02LogDown) / q11EdgeS000G038082P02LogDown)) + ((q11EdgeS000G038082P02LogK : Rat) * L2.hi)) = N3.frac (93298403703593691167301638075268991015447507336022374897155335871440014731361552776426566866967958928736709602529360884318402908754151024577098340368949821749957509) (72360650574672811956878131575554407039398985085176963729399707069459481107032161982209519493442327812728004820059644601853295705119174902022144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10337235796381830279554018796507772434199855012168137675628529581351354443861737426029931356206046830389714974294234943121899386445596414574592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1417658339308 : Int) * 10337235796381830279554018796507772434199855012168137675628529581351354443861737426029931356206046830389714974294234943121899386445596414574592000000000000000000000 ≤ (13328343386217311119231202363452564831419873288197319788156233782456641894968120068530123758307879076473439461384268280043798365569053732895605403021012693188143853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3403242797664054394762470174488748096834459253427660545990174737598326427026067247526377701522530914584492005064836305630244412641032540951838219253714836078460928 rfl
  have hInt115 : (13328343386217311119231202363452564831419873288197319788156233782456641894968120068530123758307879076473439461384268280043798365569053732895605403021012693188143853 : Int) * 1099511627776 < ((1417658339308 : Int)+1) * 10337235796381830279554018796507772434199855012168137675628529581351354443861737426029931356206046830389714974294234943121899386445596414574592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6933992998717775884791548622019024337365395758740477129638354843753028016835670178503553654683515915805222969229398637491654973804563873622753780746285163921539071 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P02LogY) * q11EdgeS000G038082P02LogP6) / ((1 : Rat) - (q11EdgeS000G038082P02LogY ^ 2))))) + ((q11EdgeS000G038082P02LogK : Rat) * L2.lo))) = N3.frac (1417658339308) 1099511627776 := root129_rdn_cert (1417658339308 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (72360650574672811956878131575554407039398985085176963729399707069459481107032161982209519493442327812728004820059644601853295705119174902022144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1417658339310 : Int)-1) * 72360650574672811956878131575554407039398985085176963729399707069459481107032161982209519493442327812728004820059644601853295705119174902022144000000000000000000000 < (93298403703593691167301638075268991015447507336022374897155335871440014731361552776426566866967958928736709602529360884318402908754151024577098340368949821749957509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31191301462967096230971576001223422799628511324867952370018967960684612640673728866935604612447092280564416157780321509138131696678129246233614919960829579424169983 rfl
  have hInt119 : (93298403703593691167301638075268991015447507336022374897155335871440014731361552776426566866967958928736709602529360884318402908754151024577098340368949821749957509 : Int) * 1099511627776 ≤ (1417658339310 : Int) * 72360650574672811956878131575554407039398985085176963729399707069459481107032161982209519493442327812728004820059644601853295705119174902022144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41169349111705715725906555574330984239770473760309011359380739108774868466358433115273914880995235532163588662279323092715164008441045655788529080039170420575830016 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P02LogY) * q11EdgeS000G038082P02LogP6) / ((1 : Rat) - (q11EdgeS000G038082P02LogY ^ 2))))) + ((q11EdgeS000G038082P02LogUp - q11EdgeS000G038082P02LogDown) / q11EdgeS000G038082P02LogDown)) + ((q11EdgeS000G038082P02LogK : Rat) * L2.hi))) = N3.frac (1417658339310) 1099511627776 := root129_rup_cert (1417658339310 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G038082P02LogPositive.lo = N3.frac (354414584827) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G038082P02LogPositive.hi = N3.frac (708829169655) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1417658339308 : Int) * 274877906944 = (354414584827 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P02LogY) * q11EdgeS000G038082P02LogP6) / ((1 : Rat) - (q11EdgeS000G038082P02LogY ^ 2))))) + ((q11EdgeS000G038082P02LogK : Rat) * L2.lo))) = q11EdgeS000G038082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1417658339310 : Int) * 549755813888 = (708829169655 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G038082P02LogY * q11EdgeS000G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P02LogY) * q11EdgeS000G038082P02LogP6) / ((1 : Rat) - (q11EdgeS000G038082P02LogY ^ 2))))) + ((q11EdgeS000G038082P02LogUp - q11EdgeS000G038082P02LogDown) / q11EdgeS000G038082P02LogDown)) + ((q11EdgeS000G038082P02LogK : Rat) * L2.hi))) = q11EdgeS000G038082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G038082P02LogValue : QI := ⟨((354414584827 : Rat) / 274877906944), ((708829169655 : Rat) / 549755813888)⟩
theorem q11EdgeS000G038082P02LogValue_exact : logI q11EdgeS000G038082P02LogArgument = q11EdgeS000G038082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082P02LogArgument q11EdgeS000G038082P02LogK q11EdgeS000G038082P02LogPositive q11EdgeS000G038082P02LogValue q11EdgeS000G038082P02LogK_exact q11EdgeS000G038082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P02LogArgument = N3.frac (355153681153356029581649254284872666282681) (97826729936379579405966631294842025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt7 : (0 : Int) * 97826729936379579405966631294842025000000 < (355153681153356029581649254284872666282681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355153681153356029581649254284872666282680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P02LogPositive.lo = N3.frac (354414584827) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G038082P02LogPositive.hi = N3.frac (708829169655) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G038082P02LogValue.lo = N3.frac (354414584827) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G038082P02LogValue.hi = N3.frac (708829169655) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (354414584827 : Int) * 274877906944 = (354414584827 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G038082P02LogPositive.lo = q11EdgeS000G038082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708829169655 : Int) * 549755813888 = (708829169655 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G038082P02LogPositive.hi = q11EdgeS000G038082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082P02AtanMagnitude : Rat := ((595572723647326210709 : Rat) / 21137928012500000000)
def q11EdgeS000G038082P02AtanReduced : Rat := ((21137928012500000000 : Rat) / 595572723647326210709)
def q11EdgeS000G038082P02AtanRatio : Rat := ((21137928012500000000 : Rat) / 595572723647326210709)
def q11EdgeS000G038082P02AtanDown : Rat := ((39023609903 : Rat) / 1099511627776)
def q11EdgeS000G038082P02AtanUp : Rat := ((2438975619 : Rat) / 68719476736)
def q11EdgeS000G038082P02AtanIndex : Nat := 0
theorem q11EdgeS000G038082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082P02AtanArgument = q11EdgeS000G038082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082P02AtanArgument = N3.frac (595572723647326210709) (21137928012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (0 : Int) * 21137928012500000000 ≤ (595572723647326210709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595572723647326210709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082P02AtanMagnitude = N3.frac (595572723647326210709) (21137928012500000000) := rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595572723647326210709 : Int) * 21137928012500000000 = (595572723647326210709 : Int) * 21137928012500000000 := rfl
  have hBridge11 : q11EdgeS000G038082P02AtanArgument = q11EdgeS000G038082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082P02AtanMagnitude = q11EdgeS000G038082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G038082P02AtanMagnitude = N3.frac (595572723647326210709) (21137928012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (1 : Int) * 21137928012500000000 < (595572723647326210709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574434795634826210708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (595572723647326210709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (595572723647326210709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21137928012500000000 * (595572723647326210709 : Int) = (21137928012500000000 : Int) * 1 * (595572723647326210709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082P02AtanMagnitude) = N3.frac (21137928012500000000) (595572723647326210709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082P02AtanReduced = N3.frac (21137928012500000000) (595572723647326210709) := rfl
  have hInt14 : (595572723647326210709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (595572723647326210709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21137928012500000000 : Int) * 595572723647326210709 = (21137928012500000000 : Int) * 595572723647326210709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082P02AtanMagnitude) = q11EdgeS000G038082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082P02AtanIndex_exact : atIdx q11EdgeS000G038082P02AtanReduced = q11EdgeS000G038082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G038082P02AtanReduced = N3.frac (21137928012500000000) (595572723647326210709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (595572723647326210709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595572723647326210708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21137928012500000000 : Int) * 8 < (1 : Int) * 595572723647326210709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426469299547326210708 rfl
  have hBridge13 : q11EdgeS000G038082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082P02AtanIndex]
theorem q11EdgeS000G038082P02AtanRatio_exact : (q11EdgeS000G038082P02AtanReduced - (q11EdgeS000G038082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082P02AtanReduced * ((q11EdgeS000G038082P02AtanIndex : Rat) / 4)) = q11EdgeS000G038082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G038082P02AtanReduced = N3.frac (21137928012500000000) (595572723647326210709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (595572723647326210709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (595572723647326210709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21137928012500000000 : Int) * 1 - (0 : Int) * 595572723647326210709) * (595572723647326210709 : Int) = (21137928012500000000 : Int) * 595572723647326210709 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082P02AtanReduced - ((q11EdgeS000G038082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (21137928012500000000) (595572723647326210709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (595572723647326210709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21137928012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 595572723647326210709 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082P02AtanReduced * ((q11EdgeS000G038082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082P02AtanReduced * ((q11EdgeS000G038082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (595572723647326210709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595572723647326210709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21137928012500000000 : Int) * 1 * (595572723647326210709 : Int) = (21137928012500000000 : Int) * 595572723647326210709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P02AtanReduced - ((q11EdgeS000G038082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P02AtanReduced * ((q11EdgeS000G038082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21137928012500000000) (595572723647326210709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082P02AtanRatio = N3.frac (21137928012500000000) (595572723647326210709) := rfl
  have hInt35 : (595572723647326210709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (595572723647326210709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21137928012500000000 : Int) * 595572723647326210709 = (21137928012500000000 : Int) * 595572723647326210709 := rfl
  have hBridge38 : ((q11EdgeS000G038082P02AtanReduced - ((q11EdgeS000G038082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P02AtanReduced * ((q11EdgeS000G038082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082P02AtanDown_exact : rdn q11EdgeS000G038082P02AtanRatio = q11EdgeS000G038082P02AtanDown := by
  have hBridge1 : q11EdgeS000G038082P02AtanRatio = N3.frac (21137928012500000000) (595572723647326210709) := rfl
  have hInt2 : 0 < (595572723647326210709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39023609903 : Int) * 595572723647326210709 ≤ (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355302079504802948773 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 < ((39023609903 : Int)+1) * 595572723647326210709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240270644142523261935 rfl
  have hBridge5 : (rdn q11EdgeS000G038082P02AtanRatio) = N3.frac (39023609903) 1099511627776 := root129_rdn_cert (39023609903 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39023609903 : Int) * 1099511627776 = (39023609903 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082P02AtanRatio) = q11EdgeS000G038082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082P02AtanUp_exact : rup q11EdgeS000G038082P02AtanRatio = q11EdgeS000G038082P02AtanUp := by
  have hBridge1 : q11EdgeS000G038082P02AtanRatio = N3.frac (21137928012500000000) (595572723647326210709) := rfl
  have hInt2 : 0 < (595572723647326210709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39023609904 : Int)-1) * 595572723647326210709 < (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 355302079504802948772 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 ≤ (39023609904 : Int) * 595572723647326210709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240270644142523261936 rfl
  have hBridge5 : (rup q11EdgeS000G038082P02AtanRatio) = N3.frac (39023609904) 1099511627776 := root129_rup_cert (39023609904 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P02AtanUp = N3.frac (2438975619) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39023609904 : Int) * 68719476736 = (2438975619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082P02AtanRatio) = q11EdgeS000G038082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082P02AtanH0 : Rat := ((8943741713959892856779918746652253229282874547910855941339509609428190267519005195014383138720639008809472140813908120233573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G038082P02AtanH1 : Rat := ((2465202096547452610300912725192526395188268157337947765365526362349228255172051985131219254830693563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G038082P02AtanH2 : Rat := ((1223324404196737867536241462538526079693830389087055772255625950837295256613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G038082P02AtanH3 : Rat := ((144547050951704032773566089149741139348852543650559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G038082P02AtanH4 : Rat := ((13284478436592167244743255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G038082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P02AtanP1 : Rat := ((1522842129861519669409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G038082P02AtanP2 : Rat := ((2319048152481169536818571604300592650409281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G038082P02AtanP3 : Rat := ((3531544227775846447527866871089677529859663542242627875665384929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G038082P02AtanP4 : Rat := ((5377984333526325754547132999628128011591093305009557929809860750793524220936810936961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G038082P02AtanP5 : Rat := ((8189821116829115274708468807255743169804296570521892787401188462206974524276441062951689664658376259126049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G038082P02AtanP6 : Rat := ((12471804632736899615212931050584218841861539898967365186139583743716318527412155475537098662556869997765014524203328853740335041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G038082P02AtanH6_exact : hsum (-q11EdgeS000G038082P02AtanDown ^ 2) 6 0 = q11EdgeS000G038082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39023609903 : Int) * (39023609903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02AtanDown ^ 2) = (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) := pow_two q11EdgeS000G038082P02AtanDown
  have hBridge8 : (q11EdgeS000G038082P02AtanDown ^ 2) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P02AtanDown ^ 2)) = N3.frac (-1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082P02AtanH5_exact : hsum (-q11EdgeS000G038082P02AtanDown ^ 2) 5 1 = q11EdgeS000G038082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39023609903 : Int) * (39023609903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02AtanDown ^ 2) = (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) := pow_two q11EdgeS000G038082P02AtanDown
  have hBridge8 : (q11EdgeS000G038082P02AtanDown ^ 2) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P02AtanDown ^ 2)) = N3.frac (-1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1522842129861519669409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH6)) = q11EdgeS000G038082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P02AtanDown ^ 2) 5 0 q11EdgeS000G038082P02AtanH6 q11EdgeS000G038082P02AtanH5 q11EdgeS000G038082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_835380d89d3da12d : q11EdgeS000G038082P02AtanH4 = N3.frac (13284478436592167244743255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanH4_exact : hsum (-q11EdgeS000G038082P02AtanDown ^ 2) 4 2 = q11EdgeS000G038082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39023609903 : Int) * (39023609903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02AtanDown ^ 2) = (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) := pow_two q11EdgeS000G038082P02AtanDown
  have hBridge8 : (q11EdgeS000G038082P02AtanDown ^ 2) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P02AtanDown ^ 2)) = N3.frac (-1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P02AtanH4 = N3.frac (13284478436592167244743255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_835380d89d3da12d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1522842129861519669409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1522842129861519669409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH5) = N3.frac (-1522842129861519669409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1522842129861519669409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13284478436592167244743255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH5)) = N3.frac (13284478436592167244743255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13284478436592167244743255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13284478436592167244743255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH5)) = q11EdgeS000G038082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P02AtanDown ^ 2) 4 1 q11EdgeS000G038082P02AtanH5 q11EdgeS000G038082P02AtanH4 q11EdgeS000G038082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_54b01e68bbcf28c1 : q11EdgeS000G038082P02AtanH3 = N3.frac (144547050951704032773566089149741139348852543650559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanH3_exact : hsum (-q11EdgeS000G038082P02AtanDown ^ 2) 3 3 = q11EdgeS000G038082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39023609903 : Int) * (39023609903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02AtanDown ^ 2) = (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) := pow_two q11EdgeS000G038082P02AtanDown
  have hBridge8 : (q11EdgeS000G038082P02AtanDown ^ 2) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P02AtanDown ^ 2)) = N3.frac (-1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P02AtanH3 = N3.frac (144547050951704032773566089149741139348852543650559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_54b01e68bbcf28c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P02AtanH4 = N3.frac (13284478436592167244743255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_835380d89d3da12d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1522842129861519669409 : Int) * (13284478436592167244743255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-20230163436479446942672755595839942440682586295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH4) = N3.frac (-20230163436479446942672755595839942440682586295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-20230163436479446942672755595839942440682586295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144547050951704032773566089149741139348852543650559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH4)) = N3.frac (144547050951704032773566089149741139348852543650559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144547050951704032773566089149741139348852543650559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144547050951704032773566089149741139348852543650559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH4)) = q11EdgeS000G038082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P02AtanDown ^ 2) 3 2 q11EdgeS000G038082P02AtanH4 q11EdgeS000G038082P02AtanH3 q11EdgeS000G038082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d12a7246493bbcfb : q11EdgeS000G038082P02AtanH2 = N3.frac (1223324404196737867536241462538526079693830389087055772255625950837295256613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanH2_exact : hsum (-q11EdgeS000G038082P02AtanDown ^ 2) 2 4 = q11EdgeS000G038082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39023609903 : Int) * (39023609903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02AtanDown ^ 2) = (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) := pow_two q11EdgeS000G038082P02AtanDown
  have hBridge8 : (q11EdgeS000G038082P02AtanDown ^ 2) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P02AtanDown ^ 2)) = N3.frac (-1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P02AtanH2 = N3.frac (1223324404196737867536241462538526079693830389087055772255625950837295256613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d12a7246493bbcfb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P02AtanH3 = N3.frac (144547050951704032773566089149741139348852543650559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_54b01e68bbcf28c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1522842129861519669409 : Int) * (144547050951704032773566089149741139348852543650559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-220122338936494572996741095263290354923190289549633144529429331698049631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH3) = N3.frac (-220122338936494572996741095263290354923190289549633144529429331698049631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-220122338936494572996741095263290354923190289549633144529429331698049631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223324404196737867536241462538526079693830389087055772255625950837295256613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH3)) = N3.frac (1223324404196737867536241462538526079693830389087055772255625950837295256613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223324404196737867536241462538526079693830389087055772255625950837295256613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223324404196737867536241462538526079693830389087055772255625950837295256613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH3)) = q11EdgeS000G038082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P02AtanDown ^ 2) 2 3 q11EdgeS000G038082P02AtanH3 q11EdgeS000G038082P02AtanH2 q11EdgeS000G038082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bc6bd69e24bdf88a : q11EdgeS000G038082P02AtanH1 = N3.frac (2465202096547452610300912725192526395188268157337947765365526362349228255172051985131219254830693563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanH1_exact : hsum (-q11EdgeS000G038082P02AtanDown ^ 2) 1 5 = q11EdgeS000G038082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39023609903 : Int) * (39023609903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02AtanDown ^ 2) = (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) := pow_two q11EdgeS000G038082P02AtanDown
  have hBridge8 : (q11EdgeS000G038082P02AtanDown ^ 2) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P02AtanDown ^ 2)) = N3.frac (-1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P02AtanH1 = N3.frac (2465202096547452610300912725192526395188268157337947765365526362349228255172051985131219254830693563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc6bd69e24bdf88a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P02AtanH2 = N3.frac (1223324404196737867536241462538526079693830389087055772255625950837295256613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d12a7246493bbcfb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1522842129861519669409 : Int) * (1223324404196737867536241462538526079693830389087055772255625950837295256613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1862929941198534865337345433306297177855565983986183923306694685435528104587850145301955581051717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH2) = N3.frac (-1862929941198534865337345433306297177855565983986183923306694685435528104587850145301955581051717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1862929941198534865337345433306297177855565983986183923306694685435528104587850145301955581051717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465202096547452610300912725192526395188268157337947765365526362349228255172051985131219254830693563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH2)) = N3.frac (2465202096547452610300912725192526395188268157337947765365526362349228255172051985131219254830693563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465202096547452610300912725192526395188268157337947765365526362349228255172051985131219254830693563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465202096547452610300912725192526395188268157337947765365526362349228255172051985131219254830693563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH2)) = q11EdgeS000G038082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P02AtanDown ^ 2) 1 4 q11EdgeS000G038082P02AtanH2 q11EdgeS000G038082P02AtanH1 q11EdgeS000G038082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1cf4a8b08a044aec : q11EdgeS000G038082P02AtanH0 = N3.frac (8943741713959892856779918746652253229282874547910855941339509609428190267519005195014383138720639008809472140813908120233573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanH0_exact : hsum (-q11EdgeS000G038082P02AtanDown ^ 2) 0 6 = q11EdgeS000G038082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39023609903 : Int) * (39023609903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P02AtanDown ^ 2) = (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) := pow_two q11EdgeS000G038082P02AtanDown
  have hBridge8 : (q11EdgeS000G038082P02AtanDown ^ 2) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P02AtanDown ^ 2)) = N3.frac (-1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P02AtanH0 = N3.frac (8943741713959892856779918746652253229282874547910855941339509609428190267519005195014383138720639008809472140813908120233573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1cf4a8b08a044aec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P02AtanH1 = N3.frac (2465202096547452610300912725192526395188268157337947765365526362349228255172051985131219254830693563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc6bd69e24bdf88a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1522842129861519669409 : Int) * (2465202096547452610300912725192526395188268157337947765365526362349228255172051985131219254830693563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3754113611245406377841184338182915269556024242403530618725060985153742769349544377338010395038577115932350071661944314267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH1) = N3.frac (-3754113611245406377841184338182915269556024242403530618725060985153742769349544377338010395038577115932350071661944314267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3754113611245406377841184338182915269556024242403530618725060985153742769349544377338010395038577115932350071661944314267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943741713959892856779918746652253229282874547910855941339509609428190267519005195014383138720639008809472140813908120233573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH1)) = N3.frac (8943741713959892856779918746652253229282874547910855941339509609428190267519005195014383138720639008809472140813908120233573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943741713959892856779918746652253229282874547910855941339509609428190267519005195014383138720639008809472140813908120233573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943741713959892856779918746652253229282874547910855941339509609428190267519005195014383138720639008809472140813908120233573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P02AtanDown ^ 2)) * q11EdgeS000G038082P02AtanH1)) = q11EdgeS000G038082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P02AtanDown ^ 2) 0 5 q11EdgeS000G038082P02AtanH1 q11EdgeS000G038082P02AtanH0 q11EdgeS000G038082P02AtanH1_exact hBridge33
theorem q11EdgeS000G038082P02AtanP0_exact : (q11EdgeS000G038082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G038082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7a7f5825ba18b025 : q11EdgeS000G038082P02AtanP1 = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanP1_exact : (q11EdgeS000G038082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G038082P02AtanP1 = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a7f5825ba18b025
  have hBridge2 : q11EdgeS000G038082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39023609903 : Int) * (39023609903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P02AtanDown ^ 2) = (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) := pow_two q11EdgeS000G038082P02AtanDown
  have hBridge10 : (q11EdgeS000G038082P02AtanDown ^ 2) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1522842129861519669409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P02AtanP0 * (q11EdgeS000G038082P02AtanDown ^ 2)) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1522842129861519669409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1522842129861519669409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P02AtanP0 * (q11EdgeS000G038082P02AtanDown ^ 2)) = q11EdgeS000G038082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P02AtanDown ^ 2) 0 q11EdgeS000G038082P02AtanP0 q11EdgeS000G038082P02AtanP1 q11EdgeS000G038082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0519caa7a1c3d582 : q11EdgeS000G038082P02AtanP2 = N3.frac (2319048152481169536818571604300592650409281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanP2_exact : (q11EdgeS000G038082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G038082P02AtanP2 = N3.frac (2319048152481169536818571604300592650409281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0519caa7a1c3d582
  have hBridge2 : q11EdgeS000G038082P02AtanP1 = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7a7f5825ba18b025
  have hBridge3 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39023609903 : Int) * (39023609903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P02AtanDown ^ 2) = (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) := pow_two q11EdgeS000G038082P02AtanDown
  have hBridge10 : (q11EdgeS000G038082P02AtanDown ^ 2) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1522842129861519669409 : Int) * (1522842129861519669409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2319048152481169536818571604300592650409281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P02AtanP1 * (q11EdgeS000G038082P02AtanDown ^ 2)) = N3.frac (2319048152481169536818571604300592650409281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2319048152481169536818571604300592650409281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2319048152481169536818571604300592650409281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P02AtanP1 * (q11EdgeS000G038082P02AtanDown ^ 2)) = q11EdgeS000G038082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P02AtanDown ^ 2) 1 q11EdgeS000G038082P02AtanP1 q11EdgeS000G038082P02AtanP2 q11EdgeS000G038082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99e3c2b6e4489fe0 : q11EdgeS000G038082P02AtanP3 = N3.frac (3531544227775846447527866871089677529859663542242627875665384929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanP3_exact : (q11EdgeS000G038082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G038082P02AtanP3 = N3.frac (3531544227775846447527866871089677529859663542242627875665384929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99e3c2b6e4489fe0
  have hBridge2 : q11EdgeS000G038082P02AtanP2 = N3.frac (2319048152481169536818571604300592650409281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0519caa7a1c3d582
  have hBridge3 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39023609903 : Int) * (39023609903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P02AtanDown ^ 2) = (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) := pow_two q11EdgeS000G038082P02AtanDown
  have hBridge10 : (q11EdgeS000G038082P02AtanDown ^ 2) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2319048152481169536818571604300592650409281 : Int) * (1522842129861519669409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3531544227775846447527866871089677529859663542242627875665384929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P02AtanP2 * (q11EdgeS000G038082P02AtanDown ^ 2)) = N3.frac (3531544227775846447527866871089677529859663542242627875665384929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3531544227775846447527866871089677529859663542242627875665384929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3531544227775846447527866871089677529859663542242627875665384929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P02AtanP2 * (q11EdgeS000G038082P02AtanDown ^ 2)) = q11EdgeS000G038082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P02AtanDown ^ 2) 2 q11EdgeS000G038082P02AtanP2 q11EdgeS000G038082P02AtanP3 q11EdgeS000G038082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_31c4747fe3f801a0 : q11EdgeS000G038082P02AtanP4 = N3.frac (5377984333526325754547132999628128011591093305009557929809860750793524220936810936961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanP4_exact : (q11EdgeS000G038082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G038082P02AtanP4 = N3.frac (5377984333526325754547132999628128011591093305009557929809860750793524220936810936961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31c4747fe3f801a0
  have hBridge2 : q11EdgeS000G038082P02AtanP3 = N3.frac (3531544227775846447527866871089677529859663542242627875665384929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99e3c2b6e4489fe0
  have hBridge3 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39023609903 : Int) * (39023609903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P02AtanDown ^ 2) = (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) := pow_two q11EdgeS000G038082P02AtanDown
  have hBridge10 : (q11EdgeS000G038082P02AtanDown ^ 2) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3531544227775846447527866871089677529859663542242627875665384929 : Int) * (1522842129861519669409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5377984333526325754547132999628128011591093305009557929809860750793524220936810936961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P02AtanP3 * (q11EdgeS000G038082P02AtanDown ^ 2)) = N3.frac (5377984333526325754547132999628128011591093305009557929809860750793524220936810936961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5377984333526325754547132999628128011591093305009557929809860750793524220936810936961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5377984333526325754547132999628128011591093305009557929809860750793524220936810936961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P02AtanP3 * (q11EdgeS000G038082P02AtanDown ^ 2)) = q11EdgeS000G038082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P02AtanDown ^ 2) 3 q11EdgeS000G038082P02AtanP3 q11EdgeS000G038082P02AtanP4 q11EdgeS000G038082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ea1b7a917c35054f : q11EdgeS000G038082P02AtanP5 = N3.frac (8189821116829115274708468807255743169804296570521892787401188462206974524276441062951689664658376259126049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanP5_exact : (q11EdgeS000G038082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G038082P02AtanP5 = N3.frac (8189821116829115274708468807255743169804296570521892787401188462206974524276441062951689664658376259126049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea1b7a917c35054f
  have hBridge2 : q11EdgeS000G038082P02AtanP4 = N3.frac (5377984333526325754547132999628128011591093305009557929809860750793524220936810936961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_31c4747fe3f801a0
  have hBridge3 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39023609903 : Int) * (39023609903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P02AtanDown ^ 2) = (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) := pow_two q11EdgeS000G038082P02AtanDown
  have hBridge10 : (q11EdgeS000G038082P02AtanDown ^ 2) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5377984333526325754547132999628128011591093305009557929809860750793524220936810936961 : Int) * (1522842129861519669409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8189821116829115274708468807255743169804296570521892787401188462206974524276441062951689664658376259126049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P02AtanP4 * (q11EdgeS000G038082P02AtanDown ^ 2)) = N3.frac (8189821116829115274708468807255743169804296570521892787401188462206974524276441062951689664658376259126049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8189821116829115274708468807255743169804296570521892787401188462206974524276441062951689664658376259126049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8189821116829115274708468807255743169804296570521892787401188462206974524276441062951689664658376259126049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P02AtanP4 * (q11EdgeS000G038082P02AtanDown ^ 2)) = q11EdgeS000G038082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P02AtanDown ^ 2) 4 q11EdgeS000G038082P02AtanP4 q11EdgeS000G038082P02AtanP5 q11EdgeS000G038082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d5c4cc4cdf5378ba : q11EdgeS000G038082P02AtanP6 = N3.frac (12471804632736899615212931050584218841861539898967365186139583743716318527412155475537098662556869997765014524203328853740335041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanP6_exact : (q11EdgeS000G038082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G038082P02AtanP6 = N3.frac (12471804632736899615212931050584218841861539898967365186139583743716318527412155475537098662556869997765014524203328853740335041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d5c4cc4cdf5378ba
  have hBridge2 : q11EdgeS000G038082P02AtanP5 = N3.frac (8189821116829115274708468807255743169804296570521892787401188462206974524276441062951689664658376259126049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea1b7a917c35054f
  have hBridge3 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39023609903 : Int) * (39023609903 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1522842129861519669409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P02AtanDown ^ 2) = (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanDown) := pow_two q11EdgeS000G038082P02AtanDown
  have hBridge10 : (q11EdgeS000G038082P02AtanDown ^ 2) = N3.frac (1522842129861519669409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8189821116829115274708468807255743169804296570521892787401188462206974524276441062951689664658376259126049 : Int) * (1522842129861519669409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12471804632736899615212931050584218841861539898967365186139583743716318527412155475537098662556869997765014524203328853740335041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P02AtanP5 * (q11EdgeS000G038082P02AtanDown ^ 2)) = N3.frac (12471804632736899615212931050584218841861539898967365186139583743716318527412155475537098662556869997765014524203328853740335041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12471804632736899615212931050584218841861539898967365186139583743716318527412155475537098662556869997765014524203328853740335041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12471804632736899615212931050584218841861539898967365186139583743716318527412155475537098662556869997765014524203328853740335041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P02AtanP5 * (q11EdgeS000G038082P02AtanDown ^ 2)) = q11EdgeS000G038082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P02AtanDown ^ 2) 5 q11EdgeS000G038082P02AtanP5 q11EdgeS000G038082P02AtanP6 q11EdgeS000G038082P02AtanP5_exact hBridge19
def q11EdgeS000G038082P02AtanSeries : QI := ⟨((5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977 : Rat) / (45045 * 2 ^ 520)), ((5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G038082P02AtanShifted : QI := ⟨((5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977 : Rat) / (45045 * 2 ^ 520)), ((5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G038082P02AtanPositive : QI := ⟨((4527653376153802152831803881100237727315581631234635232498581368762539586038840128616127908372362299038707672857500184375840804386427636941725758325843857270521191252337405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4527653376156484250602396401418656388503733415051577336746672361903067579662854444965677371647169650465975147276642636304720098861308290351567690469322691859881494993047343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G038082P02AtanValue : QI := ⟨((844050794733 : Rat) / 549755813888), ((422025397367 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c40b31e88c1fd3cc : q11EdgeS000G038082P02AtanSeries.lo = N3.frac (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de3f15533ecebd53 : q11EdgeS000G038082P02AtanSeries.hi = N3.frac (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanSeries_exact : atser q11EdgeS000G038082P02AtanRatio = q11EdgeS000G038082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082P02AtanRatio q11EdgeS000G038082P02AtanDown q11EdgeS000G038082P02AtanUp q11EdgeS000G038082P02AtanH0 q11EdgeS000G038082P02AtanP6 q11EdgeS000G038082P02AtanSeries
    q11EdgeS000G038082P02AtanDown_exact q11EdgeS000G038082P02AtanUp_exact q11EdgeS000G038082P02AtanH0_exact q11EdgeS000G038082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P02AtanDown = N3.frac (39023609903) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082P02AtanUp = N3.frac (2438975619) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G038082P02AtanH0 = N3.frac (8943741713959892856779918746652253229282874547910855941339509609428190267519005195014383138720639008809472140813908120233573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1cf4a8b08a044aec
  have hBridge7 : q11EdgeS000G038082P02AtanP6 = N3.frac (12471804632736899615212931050584218841861539898967365186139583743716318527412155475537098662556869997765014524203328853740335041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d5c4cc4cdf5378ba
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (39023609903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39023609903 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (39023609903 : Int) * (8943741713959892856779918746652253229282874547910855941339509609428190267519005195014383138720639008809472140813908120233573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (349017087718759468230655797893394217215506912796160725873662874279645587890922870368871728079614951174665421274468235400878973995873419 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanH0) = N3.frac (349017087718759468230655797893394217215506912796160725873662874279645587890922870368871728079614951174665421274468235400878973995873419) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39023609903 : Int) * (12471804632736899615212931050584218841861539898967365186139583743716318527412155475537098662556869997765014524203328853740335041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (486694838774352953817740225599234516332787179356172491551654098521585941709023367377745197612042327345466408653639857042386977096505511023 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanP6) = N3.frac (486694838774352953817740225599234516332787179356172491551654098521585941709023367377745197612042327345466408653639857042386977096505511023) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (486694838774352953817740225599234516332787179356172491551654098521585941709023367377745197612042327345466408653639857042386977096505511023 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (486694838774352953817740225599234516332787179356172491551654098521585941709023367377745197612042327345466408653639857042386977096505511023 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanP6) / (13 : Rat)) = N3.frac (486694838774352953817740225599234516332787179356172491551654098521585941709023367377745197612042327345466408653639857042386977096505511023) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((349017087718759468230655797893394217215506912796160725873662874279645587890922870368871728079614951174665421274468235400878973995873419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (486694838774352953817740225599234516332787179356172491551654098521585941709023367377745197612042327345466408653639857042386977096505511023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanH0) - ((q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanP6) / (13 : Rat))) = N3.frac (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((349017087718759468230655797893394217215506912796160725873662874279645587890922870368871728079614951174665421274468235400878973995873419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (486694838774352953817740225599234516332787179356172491551654098521585941709023367377745197612042327345466408653639857042386977096505511023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5485164994788858814596292327835152718633170019097948942679425917662775876904310995692832677322343102471844560423047992526558971955577670981167469136857171659367 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanH0) + ((q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanP6) / (13 : Rat))) = N3.frac (5485164994788858814596292327835152718633170019097948942679425917662775876904310995692832677322343102471844560423047992526558971955577670981167469136857171659367) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2438975619 : Int) * 1099511627776 - (39023609903 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G038082P02AtanUp - q11EdgeS000G038082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5485164994788858814596292327835152718633170019097948942679425917662775876904310995692832677322343102471844560423047992526558971955577670981167469136857171659367 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanH0) + ((q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P02AtanUp - q11EdgeS000G038082P02AtanDown)) = N3.frac (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082P02AtanSeries.lo = N3.frac (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c40b31e88c1fd3cc
  have hBridge52 : q11EdgeS000G038082P02AtanSeries.hi = N3.frac (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de3f15533ecebd53
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanH0) - ((q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanP6) / (13 : Rat))) = q11EdgeS000G038082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanH0) + ((q11EdgeS000G038082P02AtanDown * q11EdgeS000G038082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P02AtanUp - q11EdgeS000G038082P02AtanDown)) = q11EdgeS000G038082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_60a9e9f9072585cc : q11EdgeS000G038082P02AtanShifted.lo = N3.frac (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_010c6e7eca137f87 : q11EdgeS000G038082P02AtanShifted.hi = N3.frac (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanShifted_exact : atanS q11EdgeS000G038082P02AtanReduced = q11EdgeS000G038082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082P02AtanReduced q11EdgeS000G038082P02AtanRatio q11EdgeS000G038082P02AtanIndex q11EdgeS000G038082P02AtanSeries q11EdgeS000G038082P02AtanShifted
    q11EdgeS000G038082P02AtanIndex_exact q11EdgeS000G038082P02AtanRatio_exact q11EdgeS000G038082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P02AtanSeries.lo = N3.frac (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c40b31e88c1fd3cc
  have hBridge5 : q11EdgeS000G038082P02AtanSeries.hi = N3.frac (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_de3f15533ecebd53
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082P02AtanSeries.lo) = N3.frac (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082P02AtanSeries.hi) = N3.frac (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082P02AtanShifted.lo = N3.frac (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60a9e9f9072585cc
  have hBridge17 : q11EdgeS000G038082P02AtanShifted.hi = N3.frac (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_010c6e7eca137f87
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082P02AtanSeries.lo) = q11EdgeS000G038082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082P02AtanSeries.hi) = q11EdgeS000G038082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_39b22fdd18583af6 : q11EdgeS000G038082P02AtanPositive.lo = N3.frac (4527653376153802152831803881100237727315581631234635232498581368762539586038840128616127908372362299038707672857500184375840804386427636941725758325843857270521191252337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98fa8846e3985c60 : q11EdgeS000G038082P02AtanPositive.hi = N3.frac (4527653376156484250602396401418656388503733415051577336746672361903067579662854444965677371647169650465975147276642636304720098861308290351567690469322691859881494993047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P02AtanPositive_exact : atanP q11EdgeS000G038082P02AtanMagnitude = q11EdgeS000G038082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082P02AtanMagnitude q11EdgeS000G038082P02AtanReduced q11EdgeS000G038082P02AtanShifted q11EdgeS000G038082P02AtanPositive
    q11EdgeS000G038082P02AtanReduced_exact q11EdgeS000G038082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P02AtanMagnitude = N3.frac (595572723647326210709) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (1 : Int) * 21137928012500000000 < (595572723647326210709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 574434795634826210708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082P02AtanShifted.lo = N3.frac (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60a9e9f9072585cc
  have hBridge24 : q11EdgeS000G038082P02AtanShifted.hi = N3.frac (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_010c6e7eca137f87
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5485164994929477978045276197897736765849203195340394546015769543153226602150635865667969019680662290884339556263942396638922733283903125045641009948479012637287 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4527653376153802152831803881100237727315581631234635232498581368762539586038840128616127908372362299038707672857500184375840804386427636941725758325843857270521191252337405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P02AtanShifted.hi) = N3.frac (4527653376153802152831803881100237727315581631234635232498581368762539586038840128616127908372362299038707672857500184375840804386427636941725758325843857270521191252337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5485164994788858811223497095128886748676230255695253744493210764724500510451348092938242101278811166544070340971594664022476759985853461677425717858073980269977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4527653376156484250602396401418656388503733415051577336746672361903067579662854444965677371647169650465975147276642636304720098861308290351567690469322691859881494993047343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P02AtanShifted.lo) = N3.frac (4527653376156484250602396401418656388503733415051577336746672361903067579662854444965677371647169650465975147276642636304720098861308290351567690469322691859881494993047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082P02AtanPositive.lo = N3.frac (4527653376153802152831803881100237727315581631234635232498581368762539586038840128616127908372362299038707672857500184375840804386427636941725758325843857270521191252337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39b22fdd18583af6
  have hBridge46 : q11EdgeS000G038082P02AtanPositive.hi = N3.frac (4527653376156484250602396401418656388503733415051577336746672361903067579662854444965677371647169650465975147276642636304720098861308290351567690469322691859881494993047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98fa8846e3985c60
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4527653376153802152831803881100237727315581631234635232498581368762539586038840128616127908372362299038707672857500184375840804386427636941725758325843857270521191252337405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4527653376153802152831803881100237727315581631234635232498581368762539586038840128616127908372362299038707672857500184375840804386427636941725758325843857270521191252337405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P02AtanShifted.hi) = q11EdgeS000G038082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4527653376156484250602396401418656388503733415051577336746672361903067579662854444965677371647169650465975147276642636304720098861308290351567690469322691859881494993047343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4527653376156484250602396401418656388503733415051577336746672361903067579662854444965677371647169650465975147276642636304720098861308290351567690469322691859881494993047343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P02AtanShifted.lo) = q11EdgeS000G038082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082P02AtanValue_exact : atanI q11EdgeS000G038082P02AtanArgument = q11EdgeS000G038082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082P02AtanArgument q11EdgeS000G038082P02AtanMagnitude q11EdgeS000G038082P02AtanPositive q11EdgeS000G038082P02AtanValue
    q11EdgeS000G038082P02AtanMagnitude_exact q11EdgeS000G038082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P02AtanArgument = N3.frac (595572723647326210709) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (0 : Int) * 21137928012500000000 ≤ (595572723647326210709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595572723647326210709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P02AtanPositive.lo = N3.frac (4527653376153802152831803881100237727315581631234635232498581368762539586038840128616127908372362299038707672857500184375840804386427636941725758325843857270521191252337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39b22fdd18583af6
  have hBridge10 : q11EdgeS000G038082P02AtanPositive.hi = N3.frac (4527653376156484250602396401418656388503733415051577336746672361903067579662854444965677371647169650465975147276642636304720098861308290351567690469322691859881494993047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98fa8846e3985c60
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1688101589466 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4527653376153802152831803881100237727315581631234635232498581368762539586038840128616127908372362299038707672857500184375840804386427636941725758325843857270521191252337405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1751974520164163430957117103086949851189307138317374424433936427483437990917324462840385792758388119361044996520565709339267014915564460387254685641871079360112748749737951232 rfl
  have hInt13 : (4527653376153802152831803881100237727315581631234635232498581368762539586038840128616127908372362299038707672857500184375840804386427636941725758325843857270521191252337405557 : Int) * 1099511627776 < ((1688101589466 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1197023078489470779737765494785034225042665680962822644411560766034368946263646843653952233418018935816188817209953158632936811506623690214488984863397759039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G038082P02AtanPositive.lo) = N3.frac (1688101589466) 1099511627776 := root129_rdn_cert (1688101589466 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1688101589468 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4527653376156484250602396401418656388503733415051577336746672361903067579662854444965677371647169650465975147276642636304720098861308290351567690469322691859881494993047343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1751974607109091859577090502454367804481401767606389764094823819600961346757293725856610347188118734515568597135950892865533562479163979722861217887602337465878453218101428223 rfl
  have hInt17 : (4527653376156484250602396401418656388503733415051577336746672361903067579662854444965677371647169650465975147276642636304720098861308290351567690469322691859881494993047343499 : Int) * 1099511627776 ≤ (1688101589468 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1197022991544542351117792095417616271750571051673807304750673373916845590423677580637727678988288320661665216594567975106670263943024170878882452617666500934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G038082P02AtanPositive.hi) = N3.frac (1688101589468) 1099511627776 := root129_rup_cert (1688101589468 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082P02AtanValue.lo = N3.frac (844050794733) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G038082P02AtanValue.hi = N3.frac (422025397367) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1688101589466 : Int) * 549755813888 = (844050794733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082P02AtanPositive.lo) = q11EdgeS000G038082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1688101589468 : Int) * 274877906944 = (422025397367 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082P02AtanPositive.hi) = q11EdgeS000G038082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082P02 : EV := ⟨⟨((-629840385485 : Rat) / 1099511627776), ((-314920192741 : Rat) / 549755813888)⟩, ⟨((354414584827 : Rat) / 549755813888), ((708829169655 : Rat) / 1099511627776)⟩, ⟨((844050794733 : Rat) / 549755813888), ((422025397367 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G038082P02AtU_exact : edge q11EdgeS000G038082P02U q11EdgeS000G038082Y = q11EdgeS000G038082P02 := by
  refine q11Edge082_exact q11EdgeS000G038082P02U q11EdgeS000G038082Y q11EdgeS000G038082P02LogArgument q11EdgeS000G038082P02AtanArgument q11EdgeS000G038082P02LogValue q11EdgeS000G038082P02AtanValue q11EdgeS000G038082P02
    q11EdgeS000G038082P02LogArgument_exact q11EdgeS000G038082P02AtanArgument_exact q11EdgeS000G038082P02LogValue_exact q11EdgeS000G038082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P02U = N3.frac (595572723647326210709) (312772648958280205000) := rfl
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
  have hInt18 : (0 : Int) * 312772648958280205000 ≤ (595572723647326210709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595572723647326210709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082P02LogValue.lo = N3.frac (354414584827) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G038082P02LogValue.hi = N3.frac (708829169655) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (354414584827 : Int) * (549755813888 : Int) = (354414584827 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.lo) = N3.frac (354414584827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (708829169655 : Int) * (1099511627776 : Int) = (708829169655 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.hi) = N3.frac (708829169655) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082P02AtanValue.lo = N3.frac (844050794733) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G038082P02AtanValue.hi = N3.frac (422025397367) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((354414584827 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195341229061 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.lo) - (1 : Rat)) = N3.frac (-195341229061) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (595572723647326210709 : Int) * (-195341229061 : Int) * (171948582189965049456534487040000 : Int) = (-116339907832476000706295920214249 : Int) * 312772648958280205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.lo) - (1 : Rat))) = N3.frac (-116339907832476000706295920214249) (171948582189965049456534487040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (844050794733 : Int) * (1074678638687281559103340544 : Int) = (111509280862247300988515625 : Int) * 62554529791656041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082P02AtanValue.lo) = N3.frac (111509280862247300988515625) (1074678638687281559103340544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-116339907832476000706295920214249 : Int) * 1074678638687281559103340544 + (111509280862247300988515625 : Int) * 171948582189965049456534487040000) * (171948582189965049456534487040000 : Int) = (-98498422894516432548133420214249 : Int) * 171948582189965049456534487040000 * 1074678638687281559103340544 := rfl
  have hBridge57 : ((q11EdgeS000G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P02AtanValue.lo)) = N3.frac (-98498422894516432548133420214249) (171948582189965049456534487040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((708829169655 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390682458121 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.hi) - (1 : Rat)) = N3.frac (-390682458121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5637658432457870473984737280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (595572723647326210709 : Int) * (-390682458121 : Int) * (5637658432457870473984737280000 : Int) = (-3814423207612400470310565806849 : Int) * 312772648958280205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3814423207612400470310565806849) (5637658432457870473984737280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537339319343640779551670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (422025397367 : Int) * (537339319343640779551670272 : Int) = (55754640431189706519296875 : Int) * 62554529791656041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082P02AtanValue.hi) = N3.frac (55754640431189706519296875) (537339319343640779551670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5637658432457870473984737280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537339319343640779551670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343897164379930098913068974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3814423207612400470310565806849 : Int) * 537339319343640779551670272 + (55754640431189706519296875 : Int) * 5637658432457870473984737280000) * (343897164379930098913068974080000 : Int) = (-196996845788395016516594514217789 : Int) * 5637658432457870473984737280000 * 537339319343640779551670272 := rfl
  have hBridge77 : ((q11EdgeS000G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P02AtanValue.hi)) = N3.frac (-196996845788395016516594514217789) (343897164379930098913068974080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171948582189965049456534487040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-629840385485 : Int) * 171948582189965049456534487040000 ≤ (-98498422894516432548133420214249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8203953002086739275195955019776 rfl
  have hInt80 : (-98498422894516432548133420214249 : Int) * 1099511627776 < ((-629840385485 : Int)+1) * 171948582189965049456534487040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163744629187878310181338532020223 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P02AtanValue.lo))) = N3.frac (-629840385485) 1099511627776 := root129_rdn_cert (-629840385485 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343897164379930098913068974080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-629840385482 : Int)-1) * 343897164379930098913068974080000 < (-196996845788395016516594514217789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29935507354442297361376514932735 rfl
  have hInt84 : (-196996845788395016516594514217789 : Int) * 1099511627776 ≤ (-629840385482 : Int) * 343897164379930098913068974080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313961657025487801551692459147264 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P02AtanValue.hi))) = N3.frac (-629840385482) 1099511627776 := root129_rup_cert (-629840385482 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082P02.g.lo = N3.frac (-629840385485) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-629840385485 : Int) * 1099511627776 = (-629840385485 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P02AtanValue.lo))) = q11EdgeS000G038082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082P02.g.hi = N3.frac (-314920192741) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-629840385482 : Int) * 549755813888 = (-314920192741 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P02AtanValue.hi))) = q11EdgeS000G038082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082P02.l.lo = N3.frac (354414584827) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (354414584827 : Int) * 549755813888 = (354414584827 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.lo) = q11EdgeS000G038082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082P02.l.hi = N3.frac (708829169655) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (708829169655 : Int) * 1099511627776 = (708829169655 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P02LogValue.hi) = q11EdgeS000G038082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082P02.a.lo = N3.frac (844050794733) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (844050794733 : Int) * 549755813888 = (844050794733 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G038082P02AtanValue.lo = q11EdgeS000G038082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082P02.a.hi = N3.frac (422025397367) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (422025397367 : Int) * 274877906944 = (422025397367 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G038082P02AtanValue.hi = q11EdgeS000G038082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082P02_exact : edge (q11EdgeS000G038082X - pinnedEdge 2) q11EdgeS000G038082Y = q11EdgeS000G038082P02 := by
  rw [q11EdgeS000G038082P02U_exact]
  exact q11EdgeS000G038082P02AtU_exact

end Li2Lean.P0.Q11Data
end
