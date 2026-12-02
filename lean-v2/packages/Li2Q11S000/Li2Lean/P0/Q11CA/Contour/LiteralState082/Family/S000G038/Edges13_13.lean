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
def q11EdgeS000G038082F04U : Rat := ((2159435968438727235709 : Rat) / 312772648958280205000)
def q11EdgeS000G038082F04LogArgument : Rat := ((4663610513787565402255094999976860444732681 : Rat) / 97826729936379579405966631294842025000000)
def q11EdgeS000G038082F04AtanArgument : Rat := ((2159435968438727235709 : Rat) / 21137928012500000000)
theorem q11EdgeS000G038082F04U_exact : q11EdgeS000G038082X + frequencyEdge 4 = q11EdgeS000G038082F04U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 2 + (9 : Int) * 312772648958280205000) * (312772648958280205000 : Int) = (2159435968438727235709 : Int) * 312772648958280205000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G038082X + frequencyEdge 4) = N3.frac (2159435968438727235709) (312772648958280205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082F04U = N3.frac (2159435968438727235709) (312772648958280205000) := rfl
  have hInt9 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2159435968438727235709 : Int) * 312772648958280205000 = (2159435968438727235709 : Int) * 312772648958280205000 := rfl
  have hBridge12 : (q11EdgeS000G038082X + frequencyEdge 4) = q11EdgeS000G038082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082F04LogArgument_exact : q11EdgeS000G038082F04U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082F04LogArgument := by
  have hBridge1 : q11EdgeS000G038082F04U = N3.frac (2159435968438727235709) (312772648958280205000) := rfl
  have hInt2 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2159435968438727235709 : Int) * (2159435968438727235709 : Int) * (97826729936379579405966631294842025000000 : Int) = (4663163701786903770054938749976860444732681 : Int) * 312772648958280205000 * 312772648958280205000 := rfl
  have hBridge6 : (q11EdgeS000G038082F04U * q11EdgeS000G038082F04U) = N3.frac (4663163701786903770054938749976860444732681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04U ^ 2) = (q11EdgeS000G038082F04U * q11EdgeS000G038082F04U) := pow_two q11EdgeS000G038082F04U
  have hBridge8 : (q11EdgeS000G038082F04U ^ 2) = N3.frac (4663163701786903770054938749976860444732681) (97826729936379579405966631294842025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4663163701786903770054938749976860444732681 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 97826729936379579405966631294842025000000) * (97826729936379579405966631294842025000000 : Int) = (4663610513787565402255094999976860444732681 : Int) * 97826729936379579405966631294842025000000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082F04U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (4663610513787565402255094999976860444732681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082F04LogArgument = N3.frac (4663610513787565402255094999976860444732681) (97826729936379579405966631294842025000000) := rfl
  have hInt23 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4663610513787565402255094999976860444732681 : Int) * 97826729936379579405966631294842025000000 = (4663610513787565402255094999976860444732681 : Int) * 97826729936379579405966631294842025000000 := rfl
  have hBridge26 : ((q11EdgeS000G038082F04U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082F04AtanArgument_exact : q11EdgeS000G038082F04U / q11EdgeS000G038082Y = q11EdgeS000G038082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G038082F04U = N3.frac (2159435968438727235709) (312772648958280205000) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2159435968438727235709 : Int) * 62554529791656041 * (21137928012500000000 : Int) = (2159435968438727235709 : Int) * 312772648958280205000 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082F04U / q11EdgeS000G038082Y) = N3.frac (2159435968438727235709) (21137928012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082F04AtanArgument = N3.frac (2159435968438727235709) (21137928012500000000) := rfl
  have hInt10 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2159435968438727235709 : Int) * 21137928012500000000 = (2159435968438727235709 : Int) * 21137928012500000000 := rfl
  have hBridge13 : (q11EdgeS000G038082F04U / q11EdgeS000G038082Y) = q11EdgeS000G038082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082F04LogK : Int := 6
def q11EdgeS000G038082F04LogDown : Rat := ((819001295495 : Rat) / 1099511627776)
def q11EdgeS000G038082F04LogUp : Rat := ((102375161937 : Rat) / 137438953472)
def q11EdgeS000G038082F04LogY : Rat := ((-280510332281 : Rat) / 1918512923271)
theorem q11EdgeS000G038082F04LogK_exact : logRed q11EdgeS000G038082F04LogArgument = q11EdgeS000G038082F04LogK := by
  have hBridge1 : q11EdgeS000G038082F04LogArgument = N3.frac (4663610513787565402255094999976860444732681) (97826729936379579405966631294842025000000) := rfl
  have hInt2 : (97826729936379579405966631294842025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (27940589251644950200962230919990542377721 : Int) * 4663610513787565402255094999976860444732681 + (-1331987953396100099993433978314441938159599 : Int) * 97826729936379579405966631294842025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082F04LogArgument.num = (4663610513787565402255094999976860444732681 : Int) ∧ q11EdgeS000G038082F04LogArgument.den = (97826729936379579405966631294842025000000 : Nat) := N3.canonical hInt2 (27940589251644950200962230919990542377721) (-1331987953396100099993433978314441938159599) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4663610513787565402255094999976860444732681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4663610513787565402255094999976860444732681 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4663610513787565402255094999976860444732681 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97826729936379579405966631294842025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97826729936379579405966631294842025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97826729936379579405966631294842025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3130455357964146540990932201434944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4663610513787565402255094999976860444732681 : Int) * 1 * (3130455357964146540990932201434944800000000 : Int) = (4663610513787565402255094999976860444732681 : Int) * 97826729936379579405966631294842025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082F04LogArgument / pow2z (5 : Int)) = N3.frac (4663610513787565402255094999976860444732681) (3130455357964146540990932201434944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3130455357964146540990932201434944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3130455357964146540990932201434944799999999 rfl
  have hInt41 : (4 : Int) * 3130455357964146540990932201434944800000000 < (4663610513787565402255094999976860444732681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1469010109506110042801556194190802134198042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G038082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G038082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4663610513787565402255094999976860444732681 : Int) - (Nat.log2 97826729936379579405966631294842025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G038082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G038082F04LogDown_exact : rdn (q11EdgeS000G038082F04LogArgument / pow2z q11EdgeS000G038082F04LogK) = q11EdgeS000G038082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G038082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G038082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F04LogArgument = N3.frac (4663610513787565402255094999976860444732681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6260910715928293081981864402869889600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4663610513787565402255094999976860444732681 : Int) * 1 * (6260910715928293081981864402869889600000000 : Int) = (4663610513787565402255094999976860444732681 : Int) * 97826729936379579405966631294842025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F04LogArgument / pow2z q11EdgeS000G038082F04LogK) = N3.frac (4663610513787565402255094999976860444732681) (6260910715928293081981864402869889600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6260910715928293081981864402869889600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819001295495 : Int) * 6260910715928293081981864402869889600000000 ≤ (4663610513787565402255094999976860444732681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4033760834366536568212331594390019494547456 rfl
  have hInt18 : (4663610513787565402255094999976860444732681 : Int) * 1099511627776 < ((819001295495 : Int)+1) * 6260910715928293081981864402869889600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2227149881561756513769532808479870105452543 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082F04LogArgument / pow2z q11EdgeS000G038082F04LogK)) = N3.frac (819001295495) 1099511627776 := root129_rdn_cert (819001295495 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082F04LogDown = N3.frac (819001295495) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819001295495 : Int) * 1099511627776 = (819001295495 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082F04LogArgument / pow2z q11EdgeS000G038082F04LogK)) = q11EdgeS000G038082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082F04LogUp_exact : rup (q11EdgeS000G038082F04LogArgument / pow2z q11EdgeS000G038082F04LogK) = q11EdgeS000G038082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G038082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G038082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F04LogArgument = N3.frac (4663610513787565402255094999976860444732681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6260910715928293081981864402869889600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4663610513787565402255094999976860444732681 : Int) * 1 * (6260910715928293081981864402869889600000000 : Int) = (4663610513787565402255094999976860444732681 : Int) * 97826729936379579405966631294842025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F04LogArgument / pow2z q11EdgeS000G038082F04LogK) = N3.frac (4663610513787565402255094999976860444732681) (6260910715928293081981864402869889600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6260910715928293081981864402869889600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819001295496 : Int)-1) * 6260910715928293081981864402869889600000000 < (4663610513787565402255094999976860444732681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4033760834366536568212331594390019494547455 rfl
  have hInt18 : (4663610513787565402255094999976860444732681 : Int) * 1099511627776 ≤ (819001295496 : Int) * 6260910715928293081981864402869889600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2227149881561756513769532808479870105452544 rfl
  have hBridge19 : (rup (q11EdgeS000G038082F04LogArgument / pow2z q11EdgeS000G038082F04LogK)) = N3.frac (819001295496) 1099511627776 := root129_rup_cert (819001295496 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082F04LogUp = N3.frac (102375161937) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819001295496 : Int) * 137438953472 = (102375161937 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082F04LogArgument / pow2z q11EdgeS000G038082F04LogK)) = q11EdgeS000G038082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082F04LogY_exact : logCoordinate q11EdgeS000G038082F04LogDown = q11EdgeS000G038082F04LogY := by
  have hBridge1 : q11EdgeS000G038082F04LogDown = N3.frac (819001295495) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819001295495 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280510332281 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082F04LogDown - (1 : Rat)) = N3.frac (-280510332281) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819001295495 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918512923271 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082F04LogDown + (1 : Rat)) = N3.frac (1918512923271) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280510332281 : Int) * 1099511627776 * (1918512923271 : Int) = (-280510332281 : Int) * 1099511627776 * (1918512923271 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082F04LogDown - (1 : Rat)) / (q11EdgeS000G038082F04LogDown + (1 : Rat))) = N3.frac (-280510332281) (1918512923271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082F04LogDown = ((q11EdgeS000G038082F04LogDown - (1 : Rat)) / (q11EdgeS000G038082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082F04LogDown = N3.frac (-280510332281) (1918512923271) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt23 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280510332281 : Int) * 1918512923271 = (-280510332281 : Int) * 1918512923271 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082F04LogDown = q11EdgeS000G038082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082F04LogH0 : Rat := ((17111380095471331282142657234103577933576110966102899635369068215174767355910805097570450483353968615058355928323387000188 : Rat) / 16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765)
def q11EdgeS000G038082F04LogH1 : Rat := ((1558587117228379016639130940097951229822626276547640810373619721757557592493392188775449163057143 : Rat) / 4615637980719920381461639293889091937178556325965335048996876604756260849982767988778710875332165)
def q11EdgeS000G038082F04LogH2 : Rat := ((764091902275047331356638631436634119201408437646640686538400738552376224 : Rat) / 3762041093436637192301161149038290411133644167780325342259070761518685695)
def q11EdgeS000G038082F04LogH3 : Rat := ((267272679070403275369062870945466242807040242273 : Rat) / 1839782918134983376986377051683592805286510964411)
def q11EdgeS000G038082F04LogH4 : Rat := ((508589933617083833860500 : Rat) / 4498623356037357474081539)
def q11EdgeS000G038082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082F04LogP1 : Rat := ((78686046516397030662961 : Rat) / 3680691836757837933339441)
def q11EdgeS000G038082F04LogP2 : Rat := ((6191493916380597284684212761935083251177287521 : Rat) / 13547492397175786685081503744215547020746126192481)
def q11EdgeS000G038082F04LogP3 : Rat := ((487184178310312905236864846594000124318870020608571972584208342209681 : Rat) / 49864144674823791148864481411798431085753210878397403172852047002674943121)
def q11EdgeS000G038082F04LogP4 : Rat := ((38334596916577946601281700886650244367444760690327210245939503405100797146028252407102325441 : Rat) / 183534550251535743168301911558826255756536412452476140948293984265489863252951156208346194260935361)
def q11EdgeS000G038082F04LogP5 : Rat := ((3016397876165182488236347669737098502154869883775314386094934169359664708796285399995359722203524293890805006690801 : Rat) / 675534120873848800600769248807982169278012843680660119105645421781253722887616943075951857321233027578053753152974972873201)
def q11EdgeS000G038082F04LogP6 : Rat := ((237348423595894759417521890326531562930405025605559009553839979730469871643652626884232605486113673345058079423332194429247742761770121761 : Rat) / 2486432924151757848332956975732748938546481523689685522807238259871400242240015914991489689558452834394583631031375154333177314153992694700585220641)
theorem q11EdgeS000G038082F04LogH6_exact : hsum (q11EdgeS000G038082F04LogY ^ 2) 6 0 = q11EdgeS000G038082F04LogH6 := by
  have hBridge1 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt2 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge6 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge8 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082F04LogH5_exact : hsum (q11EdgeS000G038082F04LogY ^ 2) 5 1 = q11EdgeS000G038082F04LogH5 := by
  have hBridge1 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt2 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge6 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge8 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78686046516397030662961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3680691836757837933339441 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH6)) = q11EdgeS000G038082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F04LogY ^ 2) 5 0 q11EdgeS000G038082F04LogH6 q11EdgeS000G038082F04LogH5 q11EdgeS000G038082F04LogH6_exact hBridge32
theorem q11EdgeS000G038082F04LogH4_exact : hsum (q11EdgeS000G038082F04LogY ^ 2) 4 2 = q11EdgeS000G038082F04LogH4 := by
  have hBridge1 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt2 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge6 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge8 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F04LogH4 = N3.frac (508589933617083833860500) (4498623356037357474081539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40487610204336217266733851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78686046516397030662961 : Int) * (1 : Int) * (40487610204336217266733851 : Int) = (78686046516397030662961 : Int) * 3680691836757837933339441 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH5) = N3.frac (78686046516397030662961) (40487610204336217266733851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40487610204336217266733851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4498623356037357474081539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40487610204336217266733851 + (78686046516397030662961 : Int) * 9) * (4498623356037357474081539 : Int) = (508589933617083833860500 : Int) * 9 * 40487610204336217266733851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH5)) = N3.frac (508589933617083833860500) (4498623356037357474081539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4498623356037357474081539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4498623356037357474081539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (508589933617083833860500 : Int) * 4498623356037357474081539 = (508589933617083833860500 : Int) * 4498623356037357474081539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH5)) = q11EdgeS000G038082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F04LogY ^ 2) 4 1 q11EdgeS000G038082F04LogH5 q11EdgeS000G038082F04LogH4 q11EdgeS000G038082F04LogH5_exact hBridge32
theorem q11EdgeS000G038082F04LogH3_exact : hsum (q11EdgeS000G038082F04LogY ^ 2) 3 3 = q11EdgeS000G038082F04LogH3 := by
  have hBridge1 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt2 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge6 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge8 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F04LogH3 = N3.frac (267272679070403275369062870945466242807040242273) (1839782918134983376986377051683592805286510964411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F04LogH4 = N3.frac (508589933617083833860500) (4498623356037357474081539) := rfl
  have hInt19 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4498623356037357474081539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1839782918134983376986377051683592805286510964411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78686046516397030662961 : Int) * (508589933617083833860500 : Int) * (1839782918134983376986377051683592805286510964411 : Int) = (4446547908262792942437577847810127766110104500 : Int) * 3680691836757837933339441 * 4498623356037357474081539 := rfl
  have hBridge23 : ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH4) = N3.frac (4446547908262792942437577847810127766110104500) (1839782918134983376986377051683592805286510964411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1839782918134983376986377051683592805286510964411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1839782918134983376986377051683592805286510964411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1839782918134983376986377051683592805286510964411 + (4446547908262792942437577847810127766110104500 : Int) * 7) * (1839782918134983376986377051683592805286510964411 : Int) = (267272679070403275369062870945466242807040242273 : Int) * 7 * 1839782918134983376986377051683592805286510964411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH4)) = N3.frac (267272679070403275369062870945466242807040242273) (1839782918134983376986377051683592805286510964411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1839782918134983376986377051683592805286510964411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1839782918134983376986377051683592805286510964411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (267272679070403275369062870945466242807040242273 : Int) * 1839782918134983376986377051683592805286510964411 = (267272679070403275369062870945466242807040242273 : Int) * 1839782918134983376986377051683592805286510964411 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH4)) = q11EdgeS000G038082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F04LogY ^ 2) 3 2 q11EdgeS000G038082F04LogH4 q11EdgeS000G038082F04LogH3 q11EdgeS000G038082F04LogH4_exact hBridge32
theorem q11EdgeS000G038082F04LogH2_exact : hsum (q11EdgeS000G038082F04LogY ^ 2) 2 4 = q11EdgeS000G038082F04LogH2 := by
  have hBridge1 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt2 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge6 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge8 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F04LogH2 = N3.frac (764091902275047331356638631436634119201408437646640686538400738552376224) (3762041093436637192301161149038290411133644167780325342259070761518685695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F04LogH3 = N3.frac (267272679070403275369062870945466242807040242273) (1839782918134983376986377051683592805286510964411) := rfl
  have hInt19 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1839782918134983376986377051683592805286510964411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (752408218687327438460232229807658082226728833556065068451814152303737139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78686046516397030662961 : Int) * (267272679070403275369062870945466242807040242273 : Int) * (752408218687327438460232229807658082226728833556065068451814152303737139 : Int) = (2336736717543978579281280325795207394935920818115123617317317249727817 : Int) * 3680691836757837933339441 * 1839782918134983376986377051683592805286510964411 := rfl
  have hBridge23 : ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH3) = N3.frac (2336736717543978579281280325795207394935920818115123617317317249727817) (752408218687327438460232229807658082226728833556065068451814152303737139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (752408218687327438460232229807658082226728833556065068451814152303737139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3762041093436637192301161149038290411133644167780325342259070761518685695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 752408218687327438460232229807658082226728833556065068451814152303737139 + (2336736717543978579281280325795207394935920818115123617317317249727817 : Int) * 5) * (3762041093436637192301161149038290411133644167780325342259070761518685695 : Int) = (764091902275047331356638631436634119201408437646640686538400738552376224 : Int) * 5 * 752408218687327438460232229807658082226728833556065068451814152303737139 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH3)) = N3.frac (764091902275047331356638631436634119201408437646640686538400738552376224) (3762041093436637192301161149038290411133644167780325342259070761518685695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3762041093436637192301161149038290411133644167780325342259070761518685695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3762041093436637192301161149038290411133644167780325342259070761518685695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (764091902275047331356638631436634119201408437646640686538400738552376224 : Int) * 3762041093436637192301161149038290411133644167780325342259070761518685695 = (764091902275047331356638631436634119201408437646640686538400738552376224 : Int) * 3762041093436637192301161149038290411133644167780325342259070761518685695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH3)) = q11EdgeS000G038082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F04LogY ^ 2) 2 3 q11EdgeS000G038082F04LogH3 q11EdgeS000G038082F04LogH2 q11EdgeS000G038082F04LogH3_exact hBridge32
theorem q11EdgeS000G038082F04LogH1_exact : hsum (q11EdgeS000G038082F04LogY ^ 2) 1 5 = q11EdgeS000G038082F04LogH1 := by
  have hBridge1 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt2 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge6 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge8 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F04LogH1 = N3.frac (1558587117228379016639130940097951229822626276547640810373619721757557592493392188775449163057143) (4615637980719920381461639293889091937178556325965335048996876604756260849982767988778710875332165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F04LogH2 = N3.frac (764091902275047331356638631436634119201408437646640686538400738552376224) (3762041093436637192301161149038290411133644167780325342259070761518685695) := rfl
  have hInt19 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3762041093436637192301161149038290411133644167780325342259070761518685695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1538545993573306793820546431296363979059518775321778349665625534918753616660922662926236958444055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78686046516397030662961 : Int) * (764091902275047331356638631436634119201408437646640686538400738552376224 : Int) * (1538545993573306793820546431296363979059518775321778349665625534918753616660922662926236958444055 : Int) = (6680374551690740939528169600529083587702500408620820235998062279601325277489841949737401537696 : Int) * 3680691836757837933339441 * 3762041093436637192301161149038290411133644167780325342259070761518685695 := rfl
  have hBridge23 : ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH2) = N3.frac (6680374551690740939528169600529083587702500408620820235998062279601325277489841949737401537696) (1538545993573306793820546431296363979059518775321778349665625534918753616660922662926236958444055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1538545993573306793820546431296363979059518775321778349665625534918753616660922662926236958444055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4615637980719920381461639293889091937178556325965335048996876604756260849982767988778710875332165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1538545993573306793820546431296363979059518775321778349665625534918753616660922662926236958444055 + (6680374551690740939528169600529083587702500408620820235998062279601325277489841949737401537696 : Int) * 3) * (4615637980719920381461639293889091937178556325965335048996876604756260849982767988778710875332165 : Int) = (1558587117228379016639130940097951229822626276547640810373619721757557592493392188775449163057143 : Int) * 3 * 1538545993573306793820546431296363979059518775321778349665625534918753616660922662926236958444055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH2)) = N3.frac (1558587117228379016639130940097951229822626276547640810373619721757557592493392188775449163057143) (4615637980719920381461639293889091937178556325965335048996876604756260849982767988778710875332165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4615637980719920381461639293889091937178556325965335048996876604756260849982767988778710875332165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4615637980719920381461639293889091937178556325965335048996876604756260849982767988778710875332165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1558587117228379016639130940097951229822626276547640810373619721757557592493392188775449163057143 : Int) * 4615637980719920381461639293889091937178556325965335048996876604756260849982767988778710875332165 = (1558587117228379016639130940097951229822626276547640810373619721757557592493392188775449163057143 : Int) * 4615637980719920381461639293889091937178556325965335048996876604756260849982767988778710875332165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH2)) = q11EdgeS000G038082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F04LogY ^ 2) 1 4 q11EdgeS000G038082F04LogH2 q11EdgeS000G038082F04LogH1 q11EdgeS000G038082F04LogH2_exact hBridge32
theorem q11EdgeS000G038082F04LogH0_exact : hsum (q11EdgeS000G038082F04LogY ^ 2) 0 6 = q11EdgeS000G038082F04LogH0 := by
  have hBridge1 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt2 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge6 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge8 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082F04LogH0 = N3.frac (17111380095471331282142657234103577933576110966102899635369068215174767355910805097570450483353968615058355928323387000188) (16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082F04LogH1 = N3.frac (1558587117228379016639130940097951229822626276547640810373619721757557592493392188775449163057143) (4615637980719920381461639293889091937178556325965335048996876604756260849982767988778710875332165) := rfl
  have hInt19 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4615637980719920381461639293889091937178556325965335048996876604756260849982767988778710875332165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78686046516397030662961 : Int) * (1558587117228379016639130940097951229822626276547640810373619721757557592493392188775449163057143 : Int) * (16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765 : Int) = (122639058406089383174980652284181815473364554380765867280134425522753291521718737635675836500828918308032918074816580423 : Int) * 3680691836757837933339441 * 4615637980719920381461639293889091937178556325965335048996876604756260849982767988778710875332165 := rfl
  have hBridge23 : ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH1) = N3.frac (122639058406089383174980652284181815473364554380765867280134425522753291521718737635675836500828918308032918074816580423) (16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765 + (122639058406089383174980652284181815473364554380765867280134425522753291521718737635675836500828918308032918074816580423 : Int) * 1) * (16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765 : Int) = (17111380095471331282142657234103577933576110966102899635369068215174767355910805097570450483353968615058355928323387000188 : Int) * 1 * 16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH1)) = N3.frac (17111380095471331282142657234103577933576110966102899635369068215174767355910805097570450483353968615058355928323387000188) (16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17111380095471331282142657234103577933576110966102899635369068215174767355910805097570450483353968615058355928323387000188 : Int) * 16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765 = (17111380095471331282142657234103577933576110966102899635369068215174767355910805097570450483353968615058355928323387000188 : Int) * 16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082F04LogY ^ 2) * q11EdgeS000G038082F04LogH1)) = q11EdgeS000G038082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082F04LogY ^ 2) 0 5 q11EdgeS000G038082F04LogH1 q11EdgeS000G038082F04LogH0 q11EdgeS000G038082F04LogH1_exact hBridge32
theorem q11EdgeS000G038082F04LogP0_exact : (q11EdgeS000G038082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082F04LogP0 := by
  have hBridge1 : q11EdgeS000G038082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082F04LogP1_exact : (q11EdgeS000G038082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082F04LogP1 := by
  have hBridge1 : q11EdgeS000G038082F04LogP1 = N3.frac (78686046516397030662961) (3680691836757837933339441) := rfl
  have hBridge2 : q11EdgeS000G038082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt4 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge8 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge10 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78686046516397030662961 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1 * 3680691836757837933339441 := rfl
  have hBridge15 : (q11EdgeS000G038082F04LogP0 * (q11EdgeS000G038082F04LogY ^ 2)) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78686046516397030662961 : Int) * 3680691836757837933339441 = (78686046516397030662961 : Int) * 3680691836757837933339441 := rfl
  have hBridge19 : (q11EdgeS000G038082F04LogP0 * (q11EdgeS000G038082F04LogY ^ 2)) = q11EdgeS000G038082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F04LogY ^ 2) 0 q11EdgeS000G038082F04LogP0 q11EdgeS000G038082F04LogP1 q11EdgeS000G038082F04LogP0_exact hBridge19
theorem q11EdgeS000G038082F04LogP2_exact : (q11EdgeS000G038082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082F04LogP2 := by
  have hBridge1 : q11EdgeS000G038082F04LogP2 = N3.frac (6191493916380597284684212761935083251177287521) (13547492397175786685081503744215547020746126192481) := rfl
  have hBridge2 : q11EdgeS000G038082F04LogP1 = N3.frac (78686046516397030662961) (3680691836757837933339441) := rfl
  have hBridge3 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt4 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge8 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge10 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge9.trans hBridge8
  have hInt11 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13547492397175786685081503744215547020746126192481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78686046516397030662961 : Int) * (78686046516397030662961 : Int) * (13547492397175786685081503744215547020746126192481 : Int) = (6191493916380597284684212761935083251177287521 : Int) * 3680691836757837933339441 * 3680691836757837933339441 := rfl
  have hBridge15 : (q11EdgeS000G038082F04LogP1 * (q11EdgeS000G038082F04LogY ^ 2)) = N3.frac (6191493916380597284684212761935083251177287521) (13547492397175786685081503744215547020746126192481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13547492397175786685081503744215547020746126192481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13547492397175786685081503744215547020746126192481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6191493916380597284684212761935083251177287521 : Int) * 13547492397175786685081503744215547020746126192481 = (6191493916380597284684212761935083251177287521 : Int) * 13547492397175786685081503744215547020746126192481 := rfl
  have hBridge19 : (q11EdgeS000G038082F04LogP1 * (q11EdgeS000G038082F04LogY ^ 2)) = q11EdgeS000G038082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F04LogY ^ 2) 1 q11EdgeS000G038082F04LogP1 q11EdgeS000G038082F04LogP2 q11EdgeS000G038082F04LogP1_exact hBridge19
theorem q11EdgeS000G038082F04LogP3_exact : (q11EdgeS000G038082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082F04LogP3 := by
  have hBridge1 : q11EdgeS000G038082F04LogP3 = N3.frac (487184178310312905236864846594000124318870020608571972584208342209681) (49864144674823791148864481411798431085753210878397403172852047002674943121) := rfl
  have hBridge2 : q11EdgeS000G038082F04LogP2 = N3.frac (6191493916380597284684212761935083251177287521) (13547492397175786685081503744215547020746126192481) := rfl
  have hBridge3 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt4 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge8 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge10 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge9.trans hBridge8
  have hInt11 : (13547492397175786685081503744215547020746126192481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49864144674823791148864481411798431085753210878397403172852047002674943121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6191493916380597284684212761935083251177287521 : Int) * (78686046516397030662961 : Int) * (49864144674823791148864481411798431085753210878397403172852047002674943121 : Int) = (487184178310312905236864846594000124318870020608571972584208342209681 : Int) * 13547492397175786685081503744215547020746126192481 * 3680691836757837933339441 := rfl
  have hBridge15 : (q11EdgeS000G038082F04LogP2 * (q11EdgeS000G038082F04LogY ^ 2)) = N3.frac (487184178310312905236864846594000124318870020608571972584208342209681) (49864144674823791148864481411798431085753210878397403172852047002674943121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49864144674823791148864481411798431085753210878397403172852047002674943121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49864144674823791148864481411798431085753210878397403172852047002674943121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (487184178310312905236864846594000124318870020608571972584208342209681 : Int) * 49864144674823791148864481411798431085753210878397403172852047002674943121 = (487184178310312905236864846594000124318870020608571972584208342209681 : Int) * 49864144674823791148864481411798431085753210878397403172852047002674943121 := rfl
  have hBridge19 : (q11EdgeS000G038082F04LogP2 * (q11EdgeS000G038082F04LogY ^ 2)) = q11EdgeS000G038082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F04LogY ^ 2) 2 q11EdgeS000G038082F04LogP2 q11EdgeS000G038082F04LogP3 q11EdgeS000G038082F04LogP2_exact hBridge19
theorem q11EdgeS000G038082F04LogP4_exact : (q11EdgeS000G038082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082F04LogP4 := by
  have hBridge1 : q11EdgeS000G038082F04LogP4 = N3.frac (38334596916577946601281700886650244367444760690327210245939503405100797146028252407102325441) (183534550251535743168301911558826255756536412452476140948293984265489863252951156208346194260935361) := rfl
  have hBridge2 : q11EdgeS000G038082F04LogP3 = N3.frac (487184178310312905236864846594000124318870020608571972584208342209681) (49864144674823791148864481411798431085753210878397403172852047002674943121) := rfl
  have hBridge3 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt4 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge8 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge10 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge9.trans hBridge8
  have hInt11 : (49864144674823791148864481411798431085753210878397403172852047002674943121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183534550251535743168301911558826255756536412452476140948293984265489863252951156208346194260935361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (487184178310312905236864846594000124318870020608571972584208342209681 : Int) * (78686046516397030662961 : Int) * (183534550251535743168301911558826255756536412452476140948293984265489863252951156208346194260935361 : Int) = (38334596916577946601281700886650244367444760690327210245939503405100797146028252407102325441 : Int) * 49864144674823791148864481411798431085753210878397403172852047002674943121 * 3680691836757837933339441 := rfl
  have hBridge15 : (q11EdgeS000G038082F04LogP3 * (q11EdgeS000G038082F04LogY ^ 2)) = N3.frac (38334596916577946601281700886650244367444760690327210245939503405100797146028252407102325441) (183534550251535743168301911558826255756536412452476140948293984265489863252951156208346194260935361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183534550251535743168301911558826255756536412452476140948293984265489863252951156208346194260935361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183534550251535743168301911558826255756536412452476140948293984265489863252951156208346194260935361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38334596916577946601281700886650244367444760690327210245939503405100797146028252407102325441 : Int) * 183534550251535743168301911558826255756536412452476140948293984265489863252951156208346194260935361 = (38334596916577946601281700886650244367444760690327210245939503405100797146028252407102325441 : Int) * 183534550251535743168301911558826255756536412452476140948293984265489863252951156208346194260935361 := rfl
  have hBridge19 : (q11EdgeS000G038082F04LogP3 * (q11EdgeS000G038082F04LogY ^ 2)) = q11EdgeS000G038082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F04LogY ^ 2) 3 q11EdgeS000G038082F04LogP3 q11EdgeS000G038082F04LogP4 q11EdgeS000G038082F04LogP3_exact hBridge19
theorem q11EdgeS000G038082F04LogP5_exact : (q11EdgeS000G038082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082F04LogP5 := by
  have hBridge1 : q11EdgeS000G038082F04LogP5 = N3.frac (3016397876165182488236347669737098502154869883775314386094934169359664708796285399995359722203524293890805006690801) (675534120873848800600769248807982169278012843680660119105645421781253722887616943075951857321233027578053753152974972873201) := rfl
  have hBridge2 : q11EdgeS000G038082F04LogP4 = N3.frac (38334596916577946601281700886650244367444760690327210245939503405100797146028252407102325441) (183534550251535743168301911558826255756536412452476140948293984265489863252951156208346194260935361) := rfl
  have hBridge3 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt4 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge8 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge10 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge9.trans hBridge8
  have hInt11 : (183534550251535743168301911558826255756536412452476140948293984265489863252951156208346194260935361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (675534120873848800600769248807982169278012843680660119105645421781253722887616943075951857321233027578053753152974972873201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38334596916577946601281700886650244367444760690327210245939503405100797146028252407102325441 : Int) * (78686046516397030662961 : Int) * (675534120873848800600769248807982169278012843680660119105645421781253722887616943075951857321233027578053753152974972873201 : Int) = (3016397876165182488236347669737098502154869883775314386094934169359664708796285399995359722203524293890805006690801 : Int) * 183534550251535743168301911558826255756536412452476140948293984265489863252951156208346194260935361 * 3680691836757837933339441 := rfl
  have hBridge15 : (q11EdgeS000G038082F04LogP4 * (q11EdgeS000G038082F04LogY ^ 2)) = N3.frac (3016397876165182488236347669737098502154869883775314386094934169359664708796285399995359722203524293890805006690801) (675534120873848800600769248807982169278012843680660119105645421781253722887616943075951857321233027578053753152974972873201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675534120873848800600769248807982169278012843680660119105645421781253722887616943075951857321233027578053753152974972873201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (675534120873848800600769248807982169278012843680660119105645421781253722887616943075951857321233027578053753152974972873201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3016397876165182488236347669737098502154869883775314386094934169359664708796285399995359722203524293890805006690801 : Int) * 675534120873848800600769248807982169278012843680660119105645421781253722887616943075951857321233027578053753152974972873201 = (3016397876165182488236347669737098502154869883775314386094934169359664708796285399995359722203524293890805006690801 : Int) * 675534120873848800600769248807982169278012843680660119105645421781253722887616943075951857321233027578053753152974972873201 := rfl
  have hBridge19 : (q11EdgeS000G038082F04LogP4 * (q11EdgeS000G038082F04LogY ^ 2)) = q11EdgeS000G038082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F04LogY ^ 2) 4 q11EdgeS000G038082F04LogP4 q11EdgeS000G038082F04LogP5 q11EdgeS000G038082F04LogP4_exact hBridge19
theorem q11EdgeS000G038082F04LogP6_exact : (q11EdgeS000G038082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082F04LogP6 := by
  have hBridge1 : q11EdgeS000G038082F04LogP6 = N3.frac (237348423595894759417521890326531562930405025605559009553839979730469871643652626884232605486113673345058079423332194429247742761770121761) (2486432924151757848332956975732748938546481523689685522807238259871400242240015914991489689558452834394583631031375154333177314153992694700585220641) := rfl
  have hBridge2 : q11EdgeS000G038082F04LogP5 = N3.frac (3016397876165182488236347669737098502154869883775314386094934169359664708796285399995359722203524293890805006690801) (675534120873848800600769248807982169278012843680660119105645421781253722887616943075951857321233027578053753152974972873201) := rfl
  have hBridge3 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hInt4 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge8 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge10 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge9.trans hBridge8
  have hInt11 : (675534120873848800600769248807982169278012843680660119105645421781253722887616943075951857321233027578053753152974972873201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2486432924151757848332956975732748938546481523689685522807238259871400242240015914991489689558452834394583631031375154333177314153992694700585220641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3016397876165182488236347669737098502154869883775314386094934169359664708796285399995359722203524293890805006690801 : Int) * (78686046516397030662961 : Int) * (2486432924151757848332956975732748938546481523689685522807238259871400242240015914991489689558452834394583631031375154333177314153992694700585220641 : Int) = (237348423595894759417521890326531562930405025605559009553839979730469871643652626884232605486113673345058079423332194429247742761770121761 : Int) * 675534120873848800600769248807982169278012843680660119105645421781253722887616943075951857321233027578053753152974972873201 * 3680691836757837933339441 := rfl
  have hBridge15 : (q11EdgeS000G038082F04LogP5 * (q11EdgeS000G038082F04LogY ^ 2)) = N3.frac (237348423595894759417521890326531562930405025605559009553839979730469871643652626884232605486113673345058079423332194429247742761770121761) (2486432924151757848332956975732748938546481523689685522807238259871400242240015914991489689558452834394583631031375154333177314153992694700585220641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2486432924151757848332956975732748938546481523689685522807238259871400242240015914991489689558452834394583631031375154333177314153992694700585220641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2486432924151757848332956975732748938546481523689685522807238259871400242240015914991489689558452834394583631031375154333177314153992694700585220641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (237348423595894759417521890326531562930405025605559009553839979730469871643652626884232605486113673345058079423332194429247742761770121761 : Int) * 2486432924151757848332956975732748938546481523689685522807238259871400242240015914991489689558452834394583631031375154333177314153992694700585220641 = (237348423595894759417521890326531562930405025605559009553839979730469871643652626884232605486113673345058079423332194429247742761770121761 : Int) * 2486432924151757848332956975732748938546481523689685522807238259871400242240015914991489689558452834394583631031375154333177314153992694700585220641 := rfl
  have hBridge19 : (q11EdgeS000G038082F04LogP5 * (q11EdgeS000G038082F04LogY ^ 2)) = q11EdgeS000G038082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F04LogY ^ 2) 5 q11EdgeS000G038082F04LogP5 q11EdgeS000G038082F04LogP6 q11EdgeS000G038082F04LogP5_exact hBridge19
def q11EdgeS000G038082F04LogPositive : QI := ⟨((4248894859971 : Rat) / 1099511627776), ((4248894860037 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082F04LogPositive_exact : logPos q11EdgeS000G038082F04LogArgument q11EdgeS000G038082F04LogK = q11EdgeS000G038082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082F04LogArgument q11EdgeS000G038082F04LogK q11EdgeS000G038082F04LogDown q11EdgeS000G038082F04LogUp q11EdgeS000G038082F04LogY q11EdgeS000G038082F04LogH0 q11EdgeS000G038082F04LogP6 q11EdgeS000G038082F04LogPositive
    q11EdgeS000G038082F04LogDown_exact q11EdgeS000G038082F04LogUp_exact q11EdgeS000G038082F04LogY_exact q11EdgeS000G038082F04LogH0_exact q11EdgeS000G038082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F04LogDown = N3.frac (819001295495) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082F04LogUp = N3.frac (102375161937) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G038082F04LogY = N3.frac (-280510332281) (1918512923271) := rfl
  have hBridge7 : q11EdgeS000G038082F04LogH0 = N3.frac (17111380095471331282142657234103577933576110966102899635369068215174767355910805097570450483353968615058355928323387000188) (16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765) := rfl
  have hBridge8 : q11EdgeS000G038082F04LogP6 = N3.frac (237348423595894759417521890326531562930405025605559009553839979730469871643652626884232605486113673345058079423332194429247742761770121761) (2486432924151757848332956975732748938546481523689685522807238259871400242240015914991489689558452834394583631031375154333177314153992694700585220641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819001295495 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819001295494 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918512923271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918512923270 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280510332281 : Int) * 1 < (0 : Int) * 1918512923271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280510332280 rfl
  have hBridge16 : q11EdgeS000G038082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G038082F04LogY) = N3.frac (280510332281) (1918512923271) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280510332281) (1918512923271))
  have hInt18 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280510332281 : Int) * (17111380095471331282142657234103577933576110966102899635369068215174767355910805097570450483353968615058355928323387000188 : Int) * (32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315 : Int) = (-4799918916367152641263266542382683051318414233705252304354971065108029597493411727317715690892478795550064801659559506646091689468828 : Int) * 1918512923271 * 16988741037065241898967676581819396118102746411722133768088933789652014064389086359934774646853139696750323010248570419765 := rfl
  have hBridge22 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogH0) = N3.frac (-4799918916367152641263266542382683051318414233705252304354971065108029597493411727317715690892478795550064801659559506646091689468828) (32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4799918916367152641263266542382683051318414233705252304354971065108029597493411727317715690892478795550064801659559506646091689468828 : Int) * (32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315 : Int) = (-9599837832734305282526533084765366102636828467410504608709942130216059194986823454635431381784957591100129603319119013292183378937656 : Int) * 1 * 32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogH0)) = N3.frac (-9599837832734305282526533084765366102636828467410504608709942130216059194986823454635431381784957591100129603319119013292183378937656) (32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2486432924151757848332956975732748938546481523689685522807238259871400242240015914991489689558452834394583631031375154333177314153992694700585220641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4770253697831649567638578341644507573339532601725488810231602616184075251267950466283886717401843632542328295458889216058822791679156848966398381726423438436711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280510332281 : Int) * (237348423595894759417521890326531562930405025605559009553839979730469871643652626884232605486113673345058079423332194429247742761770121761 : Int) * (4770253697831649567638578341644507573339532601725488810231602616184075251267950466283886717401843632542328295458889216058822791679156848966398381726423438436711 : Int) = (66578685169255979831715619469086608307842175810527671010700906273696408515020417991834601884604130041359734628282602723593181466973349478915938866841 : Int) * 1918512923271 * 2486432924151757848332956975732748938546481523689685522807238259871400242240015914991489689558452834394583631031375154333177314153992694700585220641 := rfl
  have hBridge32 : ((-q11EdgeS000G038082F04LogY) * q11EdgeS000G038082F04LogP6) = N3.frac (66578685169255979831715619469086608307842175810527671010700906273696408515020417991834601884604130041359734628282602723593181466973349478915938866841) (4770253697831649567638578341644507573339532601725488810231602616184075251267950466283886717401843632542328295458889216058822791679156848966398381726423438436711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918512923271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280510332281 : Int) * (-280510332281 : Int) * (3680691836757837933339441 : Int) = (78686046516397030662961 : Int) * 1918512923271 * 1918512923271 := rfl
  have hBridge37 : (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) = N3.frac (78686046516397030662961) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G038082F04LogY ^ 2) = (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogY) := pow_two q11EdgeS000G038082F04LogY
  have hBridge39 : (q11EdgeS000G038082F04LogY ^ 2) = N3.frac (78686046516397030662961) (3680691836757837933339441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3680691836757837933339441 - (78686046516397030662961 : Int) * 1) * (3680691836757837933339441 : Int) = (3602005790241440902676480 : Int) * 1 * 3680691836757837933339441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G038082F04LogY ^ 2)) = N3.frac (3602005790241440902676480) (3680691836757837933339441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4770253697831649567638578341644507573339532601725488810231602616184075251267950466283886717401843632542328295458889216058822791679156848966398381726423438436711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3680691836757837933339441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4668274933781348686265913427339190306950174142184116678922599838983103587701202385777059785199942075285230101348202745104356887899235758740366088796725397422080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3602005790241440902676480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (66578685169255979831715619469086608307842175810527671010700906273696408515020417991834601884604130041359734628282602723593181466973349478915938866841 : Int) * 3680691836757837933339441 * (4668274933781348686265913427339190306950174142184116678922599838983103587701202385777059785199942075285230101348202745104356887899235758740366088796725397422080 : Int) = (66578685169255979831715619469086608307842175810527671010700906273696408515020417991834601884604130041359734628282602723593181466973349478915938866841 : Int) * 4770253697831649567638578341644507573339532601725488810231602616184075251267950466283886717401843632542328295458889216058822791679156848966398381726423438436711 * (3602005790241440902676480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G038082F04LogY) * q11EdgeS000G038082F04LogP6) / ((1 : Rat) - (q11EdgeS000G038082F04LogY ^ 2))) = N3.frac (66578685169255979831715619469086608307842175810527671010700906273696408515020417991834601884604130041359734628282602723593181466973349478915938866841) (4668274933781348686265913427339190306950174142184116678922599838983103587701202385777059785199942075285230101348202745104356887899235758740366088796725397422080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4668274933781348686265913427339190306950174142184116678922599838983103587701202385777059785199942075285230101348202745104356887899235758740366088796725397422080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2334137466890674343132956713669595153475087071092058339461299919491551793850601192888529892599971037642615050674101372552178443949617879370183044398362698711040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (66578685169255979831715619469086608307842175810527671010700906273696408515020417991834601884604130041359734628282602723593181466973349478915938866841 : Int) * (2334137466890674343132956713669595153475087071092058339461299919491551793850601192888529892599971037642615050674101372552178443949617879370183044398362698711040 : Int) = (66578685169255979831715619469086608307842175810527671010700906273696408515020417991834601884604130041359734628282602723593181466973349478915938866841 : Int) * 1 * 4668274933781348686265913427339190306950174142184116678922599838983103587701202385777059785199942075285230101348202745104356887899235758740366088796725397422080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G038082F04LogY) * q11EdgeS000G038082F04LogP6) / ((1 : Rat) - (q11EdgeS000G038082F04LogY ^ 2)))) = N3.frac (66578685169255979831715619469086608307842175810527671010700906273696408515020417991834601884604130041359734628282602723593181466973349478915938866841) (2334137466890674343132956713669595153475087071092058339461299919491551793850601192888529892599971037642615050674101372552178443949617879370183044398362698711040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G038082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G038082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G038082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G038082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((102375161937 : Int) * 1099511627776 - (819001295495 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G038082F04LogUp - q11EdgeS000G038082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819001295495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819001295495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819001295495 : Int) = (1 : Int) * 1099511627776 * (819001295495 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G038082F04LogUp - q11EdgeS000G038082F04LogDown) / q11EdgeS000G038082F04LogDown) = N3.frac (1) (819001295495) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2334137466890674343132956713669595153475087071092058339461299919491551793850601192888529892599971037642615050674101372552178443949617879370183044398362698711040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25675512135797417774462523850365546688225957782012641734074299114407069732356613121773828818599681414068765557415115098073962883445796673072013488381989685821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9599837832734305282526533084765366102636828467410504608709942130216059194986823454635431381784957591100129603319119013292183378937656 : Int) * 2334137466890674343132956713669595153475087071092058339461299919491551793850601192888529892599971037642615050674101372552178443949617879370183044398362698711040 - (66578685169255979831715619469086608307842175810527671010700906273696408515020417991834601884604130041359734628282602723593181466973349478915938866841 : Int) * 32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315) * (25675512135797417774462523850365546688225957782012641734074299114407069732356613121773828818599681414068765557415115098073962883445796673072013488381989685821440 : Int) = (-7562355448791130168046990480405975235721201070647315641601533654605406128282114193744569195330570283740800158900408049569385087399328256654351886375589689538707 : Int) * 32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315 * 2334137466890674343132956713669595153475087071092058339461299919491551793850601192888529892599971037642615050674101372552178443949617879370183044398362698711040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082F04LogY) * q11EdgeS000G038082F04LogP6) / ((1 : Rat) - (q11EdgeS000G038082F04LogY ^ 2))))) = N3.frac (-7562355448791130168046990480405975235721201070647315641601533654605406128282114193744569195330570283740800158900408049569385087399328256654351886375589689538707) (25675512135797417774462523850365546688225957782012641734074299114407069732356613121773828818599681414068765557415115098073962883445796673072013488381989685821440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G038082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25675512135797417774462523850365546688225957782012641734074299114407069732356613121773828818599681414068765557415115098073962883445796673072013488381989685821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2448607648448697831579449067150644940207095888329757855803899680557925198779736816575415498599975720793606334439765462691684997887210528666688298071097344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7562355448791130168046990480405975235721201070647315641601533654605406128282114193744569195330570283740800158900408049569385087399328256654351886375589689538707 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 25675512135797417774462523850365546688225957782012641734074299114407069732356613121773828818599681414068765557415115098073962883445796673072013488381989685821440) * (2448607648448697831579449067150644940207095888329757855803899680557925198779736816575415498599975720793606334439765462691684997887210528666688298071097344000000000000000000000 : Int) = (9462270510613699764802036071918673451468833871758427598829595057669825125894583426205339596892060023208790199152969058021087107747418242382022608136778879128465672792390158813 : Int) * 25675512135797417774462523850365546688225957782012641734074299114407069732356613121773828818599681414068765557415115098073962883445796673072013488381989685821440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082F04LogY) * q11EdgeS000G038082F04LogP6) / ((1 : Rat) - (q11EdgeS000G038082F04LogY ^ 2))))) + ((q11EdgeS000G038082F04LogK : Rat) * L2.lo)) = N3.frac (9462270510613699764802036071918673451468833871758427598829595057669825125894583426205339596892060023208790199152969058021087107747418242382022608136778879128465672792390158813) (2448607648448697831579449067150644940207095888329757855803899680557925198779736816575415498599975720793606334439765462691684997887210528666688298071097344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2334137466890674343132956713669595153475087071092058339461299919491551793850601192888529892599971037642615050674101372552178443949617879370183044398362698711040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5135102427159483554892504770073109337645191556402528346814859822881413946471322624354765763719936282813753111483023019614792576689159334614402697676397937164288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9599837832734305282526533084765366102636828467410504608709942130216059194986823454635431381784957591100129603319119013292183378937656 : Int) * 2334137466890674343132956713669595153475087071092058339461299919491551793850601192888529892599971037642615050674101372552178443949617879370183044398362698711040 + (66578685169255979831715619469086608307842175810527671010700906273696408515020417991834601884604130041359734628282602723593181466973349478915938866841 : Int) * 32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315) * (5135102427159483554892504770073109337645191556402528346814859822881413946471322624354765763719936282813753111483023019614792576689159334614402697676397937164288 : Int) = (-1512471089465279818864671784821646321480259137574957554753984978473997238052158641282823999902041808455901859598098777549433565496055652876187639567887806893641 : Int) * 32593119229714037398335228436125218658309209580686636596790002739890853712503912093147337000622833720636996657405481328372049706851315 * 2334137466890674343132956713669595153475087071092058339461299919491551793850601192888529892599971037642615050674101372552178443949617879370183044398362698711040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F04LogY) * q11EdgeS000G038082F04LogP6) / ((1 : Rat) - (q11EdgeS000G038082F04LogY ^ 2))))) = N3.frac (-1512471089465279818864671784821646321480259137574957554753984978473997238052158641282823999902041808455901859598098777549433565496055652876187639567887806893641) (5135102427159483554892504770073109337645191556402528346814859822881413946471322624354765763719936282813753111483023019614792576689159334614402697676397937164288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5135102427159483554892504770073109337645191556402528346814859822881413946471322624354765763719936282813753111483023019614792576689159334614402697676397937164288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819001295495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25675512135797417774462523850365546688225957782012641734074299114407069732356613121773828818599681414068765557415115098073962883445796673072013488381989685821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1512471089465279818864671784821646321480259137574957554753984978473997238052158641282823999902041808455901859598098777549433565496055652876187639567887806893641 : Int) * 819001295495 + (1 : Int) * 5135102427159483554892504770073109337645191556402528346814859822881413946471322624354765763719936282813753111483023019614792576689159334614402697676397937164288) * (25675512135797417774462523850365546688225957782012641734074299114407069732356613121773828818599681414068765557415115098073962883445796673072013488381989685821440 : Int) = (-7562355447295049312244834523672951531763684016885173306014836079970360696412712721660360515932514718306992269128319944211902705526939072754210798320684975933293 : Int) * 5135102427159483554892504770073109337645191556402528346814859822881413946471322624354765763719936282813753111483023019614792576689159334614402697676397937164288 * 819001295495 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F04LogY) * q11EdgeS000G038082F04LogP6) / ((1 : Rat) - (q11EdgeS000G038082F04LogY ^ 2))))) + ((q11EdgeS000G038082F04LogUp - q11EdgeS000G038082F04LogDown) / q11EdgeS000G038082F04LogDown)) = N3.frac (-7562355447295049312244834523672951531763684016885173306014836079970360696412712721660360515932514718306992269128319944211902705526939072754210798320684975933293) (25675512135797417774462523850365546688225957782012641734074299114407069732356613121773828818599681414068765557415115098073962883445796673072013488381989685821440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G038082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25675512135797417774462523850365546688225957782012641734074299114407069732356613121773828818599681414068765557415115098073962883445796673072013488381989685821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2448607648448697831579449067150644940207095888329757855803899680557925198779736816575415498599975720793606334439765462691684997887210528666688298071097344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7562355447295049312244834523672951531763684016885173306014836079970360696412712721660360515932514718306992269128319944211902705526939072754210798320684975933293 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 25675512135797417774462523850365546688225957782012641734074299114407069732356613121773828818599681414068765557415115098073962883445796673072013488381989685821440) * (2448607648448697831579449067150644940207095888329757855803899680557925198779736816575415498599975720793606334439765462691684997887210528666688298071097344000000000000000000000 : Int) = (9462270510756377153561287573912597421748936811065100230638453292201906852185653149980311663560779815018296697745697309844693119635624712345915055165471076321978215605719086627 : Int) * 25675512135797417774462523850365546688225957782012641734074299114407069732356613121773828818599681414068765557415115098073962883445796673072013488381989685821440 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F04LogY) * q11EdgeS000G038082F04LogP6) / ((1 : Rat) - (q11EdgeS000G038082F04LogY ^ 2))))) + ((q11EdgeS000G038082F04LogUp - q11EdgeS000G038082F04LogDown) / q11EdgeS000G038082F04LogDown)) + ((q11EdgeS000G038082F04LogK : Rat) * L2.hi)) = N3.frac (9462270510756377153561287573912597421748936811065100230638453292201906852185653149980311663560779815018296697745697309844693119635624712345915055165471076321978215605719086627) (2448607648448697831579449067150644940207095888329757855803899680557925198779736816575415498599975720793606334439765462691684997887210528666688298071097344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2448607648448697831579449067150644940207095888329757855803899680557925198779736816575415498599975720793606334439765462691684997887210528666688298071097344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248894859971 : Int) * 2448607648448697831579449067150644940207095888329757855803899680557925198779736816575415498599975720793606334439765462691684997887210528666688298071097344000000000000000000000 ≤ (9462270510613699764802036071918673451468833871758427598829595057669825125894583426205339596892060023208790199152969058021087107747418242382022608136778879128465672792390158813 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2362144637180445902003540931525316284196806827123631441576799106095349793030768316569599942843471220810355070657921328430922291889131946603269006726027085299898822164781989888 rfl
  have hInt115 : (9462270510613699764802036071918673451468833871758427598829595057669825125894583426205339596892060023208790199152969058021087107747418242382022608136778879128465672792390158813 : Int) * 1099511627776 < ((4248894859971 : Int)+1) * 2448607648448697831579449067150644940207095888329757855803899680557925198779736816575415498599975720793606334439765462691684997887210528666688298071097344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86463011268251929575908135625328656010289061206126414227100574462575405748968500005815555756504499983251263781844134260762705998078582063419291345070258700101177835218010111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082F04LogY) * q11EdgeS000G038082F04LogP6) / ((1 : Rat) - (q11EdgeS000G038082F04LogY ^ 2))))) + ((q11EdgeS000G038082F04LogK : Rat) * L2.lo))) = N3.frac (4248894859971) 1099511627776 := root129_rdn_cert (4248894859971 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2448607648448697831579449067150644940207095888329757855803899680557925198779736816575415498599975720793606334439765462691684997887210528666688298071097344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248894860037 : Int)-1) * 2448607648448697831579449067150644940207095888329757855803899680557925198779736816575415498599975720793606334439765462691684997887210528666688298071097344000000000000000000000 < (9462270510756377153561287573912597421748936811065100230638453292201906852185653149980311663560779815018296697745697309844693119635624712345915055165471076321978215605719086627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78095449528870786051605790994024632657332344197003560714072437988379032478099791022484568343372148166836771469052806772900556394683960777741944813654541056078752244723351551 rfl
  have hInt119 : (9462270510756377153561287573912597421748936811065100230638453292201906852185653149980311663560779815018296697745697309844693119635624712345915055165471076321978215605719086627 : Int) * 1099511627776 ≤ (4248894860037 : Int) * 2448607648448697831579449067150644940207095888329757855803899680557925198779736816575415498599975720793606334439765462691684997887210528666688298071097344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2370512198919827045527843276156620307549763544132754295089827242569546166301637025552930930256603572626769562970712655918784441492526567888946353257442802943921247755276648448 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F04LogY) * q11EdgeS000G038082F04LogP6) / ((1 : Rat) - (q11EdgeS000G038082F04LogY ^ 2))))) + ((q11EdgeS000G038082F04LogUp - q11EdgeS000G038082F04LogDown) / q11EdgeS000G038082F04LogDown)) + ((q11EdgeS000G038082F04LogK : Rat) * L2.hi))) = N3.frac (4248894860037) 1099511627776 := root129_rup_cert (4248894860037 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G038082F04LogPositive.lo = N3.frac (4248894859971) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G038082F04LogPositive.hi = N3.frac (4248894860037) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248894859971 : Int) * 1099511627776 = (4248894859971 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082F04LogY) * q11EdgeS000G038082F04LogP6) / ((1 : Rat) - (q11EdgeS000G038082F04LogY ^ 2))))) + ((q11EdgeS000G038082F04LogK : Rat) * L2.lo))) = q11EdgeS000G038082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248894860037 : Int) * 1099511627776 = (4248894860037 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G038082F04LogY * q11EdgeS000G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082F04LogY) * q11EdgeS000G038082F04LogP6) / ((1 : Rat) - (q11EdgeS000G038082F04LogY ^ 2))))) + ((q11EdgeS000G038082F04LogUp - q11EdgeS000G038082F04LogDown) / q11EdgeS000G038082F04LogDown)) + ((q11EdgeS000G038082F04LogK : Rat) * L2.hi))) = q11EdgeS000G038082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G038082F04LogValue : QI := ⟨((4248894859971 : Rat) / 1099511627776), ((4248894860037 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082F04LogValue_exact : logI q11EdgeS000G038082F04LogArgument = q11EdgeS000G038082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082F04LogArgument q11EdgeS000G038082F04LogK q11EdgeS000G038082F04LogPositive q11EdgeS000G038082F04LogValue q11EdgeS000G038082F04LogK_exact q11EdgeS000G038082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F04LogArgument = N3.frac (4663610513787565402255094999976860444732681) (97826729936379579405966631294842025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt7 : (0 : Int) * 97826729936379579405966631294842025000000 < (4663610513787565402255094999976860444732681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4663610513787565402255094999976860444732680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082F04LogPositive.lo = N3.frac (4248894859971) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G038082F04LogPositive.hi = N3.frac (4248894860037) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G038082F04LogValue.lo = N3.frac (4248894859971) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G038082F04LogValue.hi = N3.frac (4248894860037) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4248894859971 : Int) * 1099511627776 = (4248894859971 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G038082F04LogPositive.lo = q11EdgeS000G038082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4248894860037 : Int) * 1099511627776 = (4248894860037 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G038082F04LogPositive.hi = q11EdgeS000G038082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082F04AtanMagnitude : Rat := ((2159435968438727235709 : Rat) / 21137928012500000000)
def q11EdgeS000G038082F04AtanReduced : Rat := ((21137928012500000000 : Rat) / 2159435968438727235709)
def q11EdgeS000G038082F04AtanRatio : Rat := ((21137928012500000000 : Rat) / 2159435968438727235709)
def q11EdgeS000G038082F04AtanDown : Rat := ((10762716735 : Rat) / 1099511627776)
def q11EdgeS000G038082F04AtanUp : Rat := ((168167449 : Rat) / 17179869184)
def q11EdgeS000G038082F04AtanIndex : Nat := 0
theorem q11EdgeS000G038082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082F04AtanArgument = q11EdgeS000G038082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082F04AtanArgument = N3.frac (2159435968438727235709) (21137928012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (0 : Int) * 21137928012500000000 ≤ (2159435968438727235709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2159435968438727235709 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082F04AtanMagnitude = N3.frac (2159435968438727235709) (21137928012500000000) := rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2159435968438727235709 : Int) * 21137928012500000000 = (2159435968438727235709 : Int) * 21137928012500000000 := rfl
  have hBridge11 : q11EdgeS000G038082F04AtanArgument = q11EdgeS000G038082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082F04AtanMagnitude = q11EdgeS000G038082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G038082F04AtanMagnitude = N3.frac (2159435968438727235709) (21137928012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (1 : Int) * 21137928012500000000 < (2159435968438727235709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2138298040426227235708 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2159435968438727235709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2159435968438727235709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21137928012500000000 * (2159435968438727235709 : Int) = (21137928012500000000 : Int) * 1 * (2159435968438727235709 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082F04AtanMagnitude) = N3.frac (21137928012500000000) (2159435968438727235709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082F04AtanReduced = N3.frac (21137928012500000000) (2159435968438727235709) := rfl
  have hInt14 : (2159435968438727235709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2159435968438727235709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21137928012500000000 : Int) * 2159435968438727235709 = (21137928012500000000 : Int) * 2159435968438727235709 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082F04AtanMagnitude) = q11EdgeS000G038082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082F04AtanIndex_exact : atIdx q11EdgeS000G038082F04AtanReduced = q11EdgeS000G038082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G038082F04AtanReduced = N3.frac (21137928012500000000) (2159435968438727235709) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2159435968438727235709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2159435968438727235708 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21137928012500000000 : Int) * 8 < (1 : Int) * 2159435968438727235709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1990332544338727235708 rfl
  have hBridge13 : q11EdgeS000G038082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082F04AtanIndex]
theorem q11EdgeS000G038082F04AtanRatio_exact : (q11EdgeS000G038082F04AtanReduced - (q11EdgeS000G038082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082F04AtanReduced * ((q11EdgeS000G038082F04AtanIndex : Rat) / 4)) = q11EdgeS000G038082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G038082F04AtanReduced = N3.frac (21137928012500000000) (2159435968438727235709) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2159435968438727235709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2159435968438727235709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21137928012500000000 : Int) * 1 - (0 : Int) * 2159435968438727235709) * (2159435968438727235709 : Int) = (21137928012500000000 : Int) * 2159435968438727235709 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082F04AtanReduced - ((q11EdgeS000G038082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (21137928012500000000) (2159435968438727235709) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2159435968438727235709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21137928012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2159435968438727235709 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082F04AtanReduced * ((q11EdgeS000G038082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082F04AtanReduced * ((q11EdgeS000G038082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2159435968438727235709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2159435968438727235709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21137928012500000000 : Int) * 1 * (2159435968438727235709 : Int) = (21137928012500000000 : Int) * 2159435968438727235709 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082F04AtanReduced - ((q11EdgeS000G038082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082F04AtanReduced * ((q11EdgeS000G038082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21137928012500000000) (2159435968438727235709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082F04AtanRatio = N3.frac (21137928012500000000) (2159435968438727235709) := rfl
  have hInt35 : (2159435968438727235709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2159435968438727235709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21137928012500000000 : Int) * 2159435968438727235709 = (21137928012500000000 : Int) * 2159435968438727235709 := rfl
  have hBridge38 : ((q11EdgeS000G038082F04AtanReduced - ((q11EdgeS000G038082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082F04AtanReduced * ((q11EdgeS000G038082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082F04AtanDown_exact : rdn q11EdgeS000G038082F04AtanRatio = q11EdgeS000G038082F04AtanDown := by
  have hBridge1 : q11EdgeS000G038082F04AtanRatio = N3.frac (21137928012500000000) (2159435968438727235709) := rfl
  have hInt2 : 0 < (2159435968438727235709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10762716735 : Int) * 2159435968438727235709 ≤ (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1159362033334456109885 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 < ((10762716735 : Int)+1) * 2159435968438727235709 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000073935104271125823 rfl
  have hBridge5 : (rdn q11EdgeS000G038082F04AtanRatio) = N3.frac (10762716735) 1099511627776 := root129_rdn_cert (10762716735 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10762716735 : Int) * 1099511627776 = (10762716735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082F04AtanRatio) = q11EdgeS000G038082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082F04AtanUp_exact : rup q11EdgeS000G038082F04AtanRatio = q11EdgeS000G038082F04AtanUp := by
  have hBridge1 : q11EdgeS000G038082F04AtanRatio = N3.frac (21137928012500000000) (2159435968438727235709) := rfl
  have hInt2 : 0 < (2159435968438727235709 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10762716736 : Int)-1) * 2159435968438727235709 < (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159362033334456109884 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 ≤ (10762716736 : Int) * 2159435968438727235709 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1000073935104271125824 rfl
  have hBridge5 : (rup q11EdgeS000G038082F04AtanRatio) = N3.frac (10762716736) 1099511627776 := root129_rup_cert (10762716736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082F04AtanUp = N3.frac (168167449) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10762716736 : Int) * 17179869184 = (168167449 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082F04AtanRatio) = q11EdgeS000G038082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082F04AtanH0 : Rat := ((198826890419522126539561544046328255464021908997042605455289203379700691128916842526251518958845840719683575813517432653177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS000G038082F04AtanH1 : Rat := ((164461546907425186439004011445130390208463093510612451613921432599995563911132652133641185495655957 : Rat) / (231 * 2 ^ 320))
def q11EdgeS000G038082F04AtanH2 : Rat := ((136037913478344784081714718063004630798007105096376949435612842980552822877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G038082F04AtanH3 : Rat := ((16075320008370016975863644537811536357978112258311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G038082F04AtanH4 : Rat := ((13297141491117260280225911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G038082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082F04AtanP1 : Rat := ((115836071517849060225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G038082F04AtanP2 : Rat := ((13417995464688242283180401125915677050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G038082F04AtanP3 : Rat := ((1554287882273801567471805489582127354043233347635755998890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G038082F04AtanP4 : Rat := ((180042602290394238964168929042831466478094793373857357119727328367291298812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G038082F04AtanP5 : Rat := ((20855427755169762079188527712948345144965692118724449660310679777046878770223996871809443271962890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G038082F04AtanP6 : Rat := ((2415810820983178840863032596587173234296420302118130833835819167034472423630698284476697062131425701469166376230712890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G038082F04AtanH6_exact : hsum (-q11EdgeS000G038082F04AtanDown ^ 2) 6 0 = q11EdgeS000G038082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10762716735 : Int) * (10762716735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04AtanDown ^ 2) = (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) := pow_two q11EdgeS000G038082F04AtanDown
  have hBridge8 : (q11EdgeS000G038082F04AtanDown ^ 2) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F04AtanDown ^ 2)) = N3.frac (-115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082F04AtanH5_exact : hsum (-q11EdgeS000G038082F04AtanDown ^ 2) 5 1 = q11EdgeS000G038082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10762716735 : Int) * (10762716735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04AtanDown ^ 2) = (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) := pow_two q11EdgeS000G038082F04AtanDown
  have hBridge8 : (q11EdgeS000G038082F04AtanDown ^ 2) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F04AtanDown ^ 2)) = N3.frac (-115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-115836071517849060225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH6)) = q11EdgeS000G038082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F04AtanDown ^ 2) 5 0 q11EdgeS000G038082F04AtanH6 q11EdgeS000G038082F04AtanH5 q11EdgeS000G038082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_136b5f021cdad4ca : q11EdgeS000G038082F04AtanH4 = N3.frac (13297141491117260280225911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanH4_exact : hsum (-q11EdgeS000G038082F04AtanDown ^ 2) 4 2 = q11EdgeS000G038082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10762716735 : Int) * (10762716735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04AtanDown ^ 2) = (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) := pow_two q11EdgeS000G038082F04AtanDown
  have hBridge8 : (q11EdgeS000G038082F04AtanDown ^ 2) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F04AtanDown ^ 2)) = N3.frac (-115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F04AtanH4 = N3.frac (13297141491117260280225911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_136b5f021cdad4ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-115836071517849060225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-115836071517849060225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH5) = N3.frac (-115836071517849060225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-115836071517849060225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297141491117260280225911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH5)) = N3.frac (13297141491117260280225911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297141491117260280225911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297141491117260280225911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH5)) = q11EdgeS000G038082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F04AtanDown ^ 2) 4 1 q11EdgeS000G038082F04AtanH5 q11EdgeS000G038082F04AtanH4 q11EdgeS000G038082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c76174a920c91e80 : q11EdgeS000G038082F04AtanH3 = N3.frac (16075320008370016975863644537811536357978112258311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanH3_exact : hsum (-q11EdgeS000G038082F04AtanDown ^ 2) 3 3 = q11EdgeS000G038082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10762716735 : Int) * (10762716735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04AtanDown ^ 2) = (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) := pow_two q11EdgeS000G038082F04AtanDown
  have hBridge8 : (q11EdgeS000G038082F04AtanDown ^ 2) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F04AtanDown ^ 2)) = N3.frac (-115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F04AtanH3 = N3.frac (16075320008370016975863644537811536357978112258311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c76174a920c91e80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F04AtanH4 = N3.frac (13297141491117260280225911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_136b5f021cdad4ca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-115836071517849060225 : Int) * (13297141491117260280225911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-171143181416446339555517438225265462449387775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH4) = N3.frac (-171143181416446339555517438225265462449387775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-171143181416446339555517438225265462449387775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075320008370016975863644537811536357978112258311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH4)) = N3.frac (16075320008370016975863644537811536357978112258311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075320008370016975863644537811536357978112258311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075320008370016975863644537811536357978112258311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH4)) = q11EdgeS000G038082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F04AtanDown ^ 2) 3 2 q11EdgeS000G038082F04AtanH4 q11EdgeS000G038082F04AtanH3 q11EdgeS000G038082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_89c3dd0e587f7a57 : q11EdgeS000G038082F04AtanH2 = N3.frac (136037913478344784081714718063004630798007105096376949435612842980552822877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanH2_exact : hsum (-q11EdgeS000G038082F04AtanDown ^ 2) 2 4 = q11EdgeS000G038082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10762716735 : Int) * (10762716735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04AtanDown ^ 2) = (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) := pow_two q11EdgeS000G038082F04AtanDown
  have hBridge8 : (q11EdgeS000G038082F04AtanDown ^ 2) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F04AtanDown ^ 2)) = N3.frac (-115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F04AtanH2 = N3.frac (136037913478344784081714718063004630798007105096376949435612842980552822877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89c3dd0e587f7a57
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F04AtanH3 = N3.frac (16075320008370016975863644537811536357978112258311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c76174a920c91e80
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-115836071517849060225 : Int) * (16075320008370016975863644537811536357978112258311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-1862101918161859239837898840018984141830992609142067950166903795779975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH3) = N3.frac (-1862101918161859239837898840018984141830992609142067950166903795779975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-1862101918161859239837898840018984141830992609142067950166903795779975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136037913478344784081714718063004630798007105096376949435612842980552822877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH3)) = N3.frac (136037913478344784081714718063004630798007105096376949435612842980552822877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136037913478344784081714718063004630798007105096376949435612842980552822877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136037913478344784081714718063004630798007105096376949435612842980552822877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH3)) = q11EdgeS000G038082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F04AtanDown ^ 2) 2 3 q11EdgeS000G038082F04AtanH3 q11EdgeS000G038082F04AtanH2 q11EdgeS000G038082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_214613dac922b8f8 : q11EdgeS000G038082F04AtanH1 = N3.frac (164461546907425186439004011445130390208463093510612451613921432599995563911132652133641185495655957) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanH1_exact : hsum (-q11EdgeS000G038082F04AtanDown ^ 2) 1 5 = q11EdgeS000G038082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10762716735 : Int) * (10762716735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04AtanDown ^ 2) = (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) := pow_two q11EdgeS000G038082F04AtanDown
  have hBridge8 : (q11EdgeS000G038082F04AtanDown ^ 2) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F04AtanDown ^ 2)) = N3.frac (-115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F04AtanH1 = N3.frac (164461546907425186439004011445130390208463093510612451613921432599995563911132652133641185495655957) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_214613dac922b8f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F04AtanH2 = N3.frac (136037913478344784081714718063004630798007105096376949435612842980552822877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_89c3dd0e587f7a57
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-115836071517849060225 : Int) * (136037913478344784081714718063004630798007105096376949435612842980552822877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-3151619494963301804219976641707538648384903616603890666923734105118324658890072708965066153465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH2) = N3.frac (-3151619494963301804219976641707538648384903616603890666923734105118324658890072708965066153465) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-3151619494963301804219976641707538648384903616603890666923734105118324658890072708965066153465 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164461546907425186439004011445130390208463093510612451613921432599995563911132652133641185495655957 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH2)) = N3.frac (164461546907425186439004011445130390208463093510612451613921432599995563911132652133641185495655957) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164461546907425186439004011445130390208463093510612451613921432599995563911132652133641185495655957 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164461546907425186439004011445130390208463093510612451613921432599995563911132652133641185495655957 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH2)) = q11EdgeS000G038082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F04AtanDown ^ 2) 1 4 q11EdgeS000G038082F04AtanH2 q11EdgeS000G038082F04AtanH1 q11EdgeS000G038082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5b96c53ba6bb2d0f : q11EdgeS000G038082F04AtanH0 = N3.frac (198826890419522126539561544046328255464021908997042605455289203379700691128916842526251518958845840719683575813517432653177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanH0_exact : hsum (-q11EdgeS000G038082F04AtanDown ^ 2) 0 6 = q11EdgeS000G038082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10762716735 : Int) * (10762716735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082F04AtanDown ^ 2) = (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) := pow_two q11EdgeS000G038082F04AtanDown
  have hBridge8 : (q11EdgeS000G038082F04AtanDown ^ 2) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082F04AtanDown ^ 2)) = N3.frac (-115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082F04AtanH0 = N3.frac (198826890419522126539561544046328255464021908997042605455289203379700691128916842526251518958845840719683575813517432653177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b96c53ba6bb2d0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082F04AtanH1 = N3.frac (164461546907425186439004011445130390208463093510612451613921432599995563911132652133641185495655957) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_214613dac922b8f8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-115836071517849060225 : Int) * (164461546907425186439004011445130390208463093510612451613921432599995563911132652133641185495655957 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-6350193169834863944232197903658859365437050807605032671567073929175766379929460231173243724772300880968428384124336775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH1) = N3.frac (-6350193169834863944232197903658859365437050807605032671567073929175766379929460231173243724772300880968428384124336775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-6350193169834863944232197903658859365437050807605032671567073929175766379929460231173243724772300880968428384124336775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198826890419522126539561544046328255464021908997042605455289203379700691128916842526251518958845840719683575813517432653177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH1)) = N3.frac (198826890419522126539561544046328255464021908997042605455289203379700691128916842526251518958845840719683575813517432653177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198826890419522126539561544046328255464021908997042605455289203379700691128916842526251518958845840719683575813517432653177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198826890419522126539561544046328255464021908997042605455289203379700691128916842526251518958845840719683575813517432653177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082F04AtanDown ^ 2)) * q11EdgeS000G038082F04AtanH1)) = q11EdgeS000G038082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082F04AtanDown ^ 2) 0 5 q11EdgeS000G038082F04AtanH1 q11EdgeS000G038082F04AtanH0 q11EdgeS000G038082F04AtanH1_exact hBridge33
theorem q11EdgeS000G038082F04AtanP0_exact : (q11EdgeS000G038082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G038082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_62d2fb90dddb232c : q11EdgeS000G038082F04AtanP1 = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanP1_exact : (q11EdgeS000G038082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G038082F04AtanP1 = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62d2fb90dddb232c
  have hBridge2 : q11EdgeS000G038082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10762716735 : Int) * (10762716735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F04AtanDown ^ 2) = (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) := pow_two q11EdgeS000G038082F04AtanDown
  have hBridge10 : (q11EdgeS000G038082F04AtanDown ^ 2) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (115836071517849060225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F04AtanP0 * (q11EdgeS000G038082F04AtanDown ^ 2)) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115836071517849060225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (115836071517849060225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F04AtanP0 * (q11EdgeS000G038082F04AtanDown ^ 2)) = q11EdgeS000G038082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F04AtanDown ^ 2) 0 q11EdgeS000G038082F04AtanP0 q11EdgeS000G038082F04AtanP1 q11EdgeS000G038082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0a103241dc4c7002 : q11EdgeS000G038082F04AtanP2 = N3.frac (13417995464688242283180401125915677050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanP2_exact : (q11EdgeS000G038082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G038082F04AtanP2 = N3.frac (13417995464688242283180401125915677050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a103241dc4c7002
  have hBridge2 : q11EdgeS000G038082F04AtanP1 = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62d2fb90dddb232c
  have hBridge3 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10762716735 : Int) * (10762716735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F04AtanDown ^ 2) = (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) := pow_two q11EdgeS000G038082F04AtanDown
  have hBridge10 : (q11EdgeS000G038082F04AtanDown ^ 2) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115836071517849060225 : Int) * (115836071517849060225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (13417995464688242283180401125915677050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F04AtanP1 * (q11EdgeS000G038082F04AtanDown ^ 2)) = N3.frac (13417995464688242283180401125915677050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13417995464688242283180401125915677050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (13417995464688242283180401125915677050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F04AtanP1 * (q11EdgeS000G038082F04AtanDown ^ 2)) = q11EdgeS000G038082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F04AtanDown ^ 2) 1 q11EdgeS000G038082F04AtanP1 q11EdgeS000G038082F04AtanP2 q11EdgeS000G038082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9cf20ddc7b60295d : q11EdgeS000G038082F04AtanP3 = N3.frac (1554287882273801567471805489582127354043233347635755998890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanP3_exact : (q11EdgeS000G038082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G038082F04AtanP3 = N3.frac (1554287882273801567471805489582127354043233347635755998890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9cf20ddc7b60295d
  have hBridge2 : q11EdgeS000G038082F04AtanP2 = N3.frac (13417995464688242283180401125915677050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a103241dc4c7002
  have hBridge3 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10762716735 : Int) * (10762716735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F04AtanDown ^ 2) = (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) := pow_two q11EdgeS000G038082F04AtanDown
  have hBridge10 : (q11EdgeS000G038082F04AtanDown ^ 2) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13417995464688242283180401125915677050625 : Int) * (115836071517849060225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1554287882273801567471805489582127354043233347635755998890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F04AtanP2 * (q11EdgeS000G038082F04AtanDown ^ 2)) = N3.frac (1554287882273801567471805489582127354043233347635755998890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1554287882273801567471805489582127354043233347635755998890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1554287882273801567471805489582127354043233347635755998890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F04AtanP2 * (q11EdgeS000G038082F04AtanDown ^ 2)) = q11EdgeS000G038082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F04AtanDown ^ 2) 2 q11EdgeS000G038082F04AtanP2 q11EdgeS000G038082F04AtanP3 q11EdgeS000G038082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_420018edaf8fca5b : q11EdgeS000G038082F04AtanP4 = N3.frac (180042602290394238964168929042831466478094793373857357119727328367291298812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanP4_exact : (q11EdgeS000G038082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G038082F04AtanP4 = N3.frac (180042602290394238964168929042831466478094793373857357119727328367291298812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_420018edaf8fca5b
  have hBridge2 : q11EdgeS000G038082F04AtanP3 = N3.frac (1554287882273801567471805489582127354043233347635755998890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9cf20ddc7b60295d
  have hBridge3 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10762716735 : Int) * (10762716735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F04AtanDown ^ 2) = (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) := pow_two q11EdgeS000G038082F04AtanDown
  have hBridge10 : (q11EdgeS000G038082F04AtanDown ^ 2) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1554287882273801567471805489582127354043233347635755998890625 : Int) * (115836071517849060225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (180042602290394238964168929042831466478094793373857357119727328367291298812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F04AtanP3 * (q11EdgeS000G038082F04AtanDown ^ 2)) = N3.frac (180042602290394238964168929042831466478094793373857357119727328367291298812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180042602290394238964168929042831466478094793373857357119727328367291298812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (180042602290394238964168929042831466478094793373857357119727328367291298812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F04AtanP3 * (q11EdgeS000G038082F04AtanDown ^ 2)) = q11EdgeS000G038082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F04AtanDown ^ 2) 3 q11EdgeS000G038082F04AtanP3 q11EdgeS000G038082F04AtanP4 q11EdgeS000G038082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4bbc2bf7187fdc5b : q11EdgeS000G038082F04AtanP5 = N3.frac (20855427755169762079188527712948345144965692118724449660310679777046878770223996871809443271962890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanP5_exact : (q11EdgeS000G038082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G038082F04AtanP5 = N3.frac (20855427755169762079188527712948345144965692118724449660310679777046878770223996871809443271962890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bbc2bf7187fdc5b
  have hBridge2 : q11EdgeS000G038082F04AtanP4 = N3.frac (180042602290394238964168929042831466478094793373857357119727328367291298812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_420018edaf8fca5b
  have hBridge3 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10762716735 : Int) * (10762716735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F04AtanDown ^ 2) = (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) := pow_two q11EdgeS000G038082F04AtanDown
  have hBridge10 : (q11EdgeS000G038082F04AtanDown ^ 2) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180042602290394238964168929042831466478094793373857357119727328367291298812890625 : Int) * (115836071517849060225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (20855427755169762079188527712948345144965692118724449660310679777046878770223996871809443271962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F04AtanP4 * (q11EdgeS000G038082F04AtanDown ^ 2)) = N3.frac (20855427755169762079188527712948345144965692118724449660310679777046878770223996871809443271962890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20855427755169762079188527712948345144965692118724449660310679777046878770223996871809443271962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (20855427755169762079188527712948345144965692118724449660310679777046878770223996871809443271962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F04AtanP4 * (q11EdgeS000G038082F04AtanDown ^ 2)) = q11EdgeS000G038082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F04AtanDown ^ 2) 4 q11EdgeS000G038082F04AtanP4 q11EdgeS000G038082F04AtanP5 q11EdgeS000G038082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a66e8a49ee92700e : q11EdgeS000G038082F04AtanP6 = N3.frac (2415810820983178840863032596587173234296420302118130833835819167034472423630698284476697062131425701469166376230712890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanP6_exact : (q11EdgeS000G038082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G038082F04AtanP6 = N3.frac (2415810820983178840863032596587173234296420302118130833835819167034472423630698284476697062131425701469166376230712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a66e8a49ee92700e
  have hBridge2 : q11EdgeS000G038082F04AtanP5 = N3.frac (20855427755169762079188527712948345144965692118724449660310679777046878770223996871809443271962890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4bbc2bf7187fdc5b
  have hBridge3 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10762716735 : Int) * (10762716735 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (115836071517849060225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082F04AtanDown ^ 2) = (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanDown) := pow_two q11EdgeS000G038082F04AtanDown
  have hBridge10 : (q11EdgeS000G038082F04AtanDown ^ 2) = N3.frac (115836071517849060225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20855427755169762079188527712948345144965692118724449660310679777046878770223996871809443271962890625 : Int) * (115836071517849060225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2415810820983178840863032596587173234296420302118130833835819167034472423630698284476697062131425701469166376230712890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082F04AtanP5 * (q11EdgeS000G038082F04AtanDown ^ 2)) = N3.frac (2415810820983178840863032596587173234296420302118130833835819167034472423630698284476697062131425701469166376230712890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2415810820983178840863032596587173234296420302118130833835819167034472423630698284476697062131425701469166376230712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2415810820983178840863032596587173234296420302118130833835819167034472423630698284476697062131425701469166376230712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082F04AtanP5 * (q11EdgeS000G038082F04AtanDown ^ 2)) = q11EdgeS000G038082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082F04AtanDown ^ 2) 5 q11EdgeS000G038082F04AtanP5 q11EdgeS000G038082F04AtanP6 q11EdgeS000G038082F04AtanP5_exact hBridge19
def q11EdgeS000G038082F04AtanSeries : QI := ⟨((33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485 : Rat) / (1001 * 2 ^ 520)), ((33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G038082F04AtanShifted : QI := ⟨((33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485 : Rat) / (1001 * 2 ^ 520)), ((33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS000G038082F04AtanPositive : QI := ⟨((511489873322511026252638394978374666918645920421791781586200410472424306767679817191322081337107784102118408688520065712573440258178118534807850392437202607660279659547906173 : Rat) / (95462799072265625 * 2 ^ 520)), ((511489873322809037108889679422439352032894803486647624163988999878148554059099923453795072011073931404588296175850460243201325857974168133536339512986152060162241034383732611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G038082F04AtanValue : QI := ⟨((858173226587 : Rat) / 549755813888), ((214543306647 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_c220a8741fc5468c : q11EdgeS000G038082F04AtanSeries.lo = N3.frac (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc98b529658c5391 : q11EdgeS000G038082F04AtanSeries.hi = N3.frac (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanSeries_exact : atser q11EdgeS000G038082F04AtanRatio = q11EdgeS000G038082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082F04AtanRatio q11EdgeS000G038082F04AtanDown q11EdgeS000G038082F04AtanUp q11EdgeS000G038082F04AtanH0 q11EdgeS000G038082F04AtanP6 q11EdgeS000G038082F04AtanSeries
    q11EdgeS000G038082F04AtanDown_exact q11EdgeS000G038082F04AtanUp_exact q11EdgeS000G038082F04AtanH0_exact q11EdgeS000G038082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F04AtanDown = N3.frac (10762716735) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082F04AtanUp = N3.frac (168167449) (17179869184) := rfl
  have hBridge6 : q11EdgeS000G038082F04AtanH0 = N3.frac (198826890419522126539561544046328255464021908997042605455289203379700691128916842526251518958845840719683575813517432653177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b96c53ba6bb2d0f
  have hBridge7 : q11EdgeS000G038082F04AtanP6 = N3.frac (2415810820983178840863032596587173234296420302118130833835819167034472423630698284476697062131425701469166376230712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a66e8a49ee92700e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10762716735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10762716735 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (10762716735 : Int) * (198826890419522126539561544046328255464021908997042605455289203379700691128916842526251518958845840719683575813517432653177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (2139917500886201962010126669669856730385983790369117515241643403479523187704259343480646899917539906198882865312785311630583548817095 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanH0) = N3.frac (2139917500886201962010126669669856730385983790369117515241643403479523187704259343480646899917539906198882865312785311630583548817095) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10762716735 : Int) * (2415810820983178840863032596587173234296420302118130833835819167034472423630698284476697062131425701469166376230712890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (26000687551589748064054462770139273255106158736200562672244275191475676675706125886073138188127230166611311043957599848909912109375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanP6) = N3.frac (26000687551589748064054462770139273255106158736200562672244275191475676675706125886073138188127230166611311043957599848909912109375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (26000687551589748064054462770139273255106158736200562672244275191475676675706125886073138188127230166611311043957599848909912109375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (26000687551589748064054462770139273255106158736200562672244275191475676675706125886073138188127230166611311043957599848909912109375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanP6) / (13 : Rat)) = N3.frac (26000687551589748064054462770139273255106158736200562672244275191475676675706125886073138188127230166611311043957599848909912109375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((2139917500886201962010126669669856730385983790369117515241643403479523187704259343480646899917539906198882865312785311630583548817095 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (26000687551589748064054462770139273255106158736200562672244275191475676675706125886073138188127230166611311043957599848909912109375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanH0) - ((q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanP6) / (13 : Rat))) = N3.frac (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((2139917500886201962010126669669856730385983790369117515241643403479523187704259343480646899917539906198882865312785311630583548817095 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (26000687551589748064054462770139273255106158736200562672244275191475676675706125886073138188127230166611311043957599848909912109375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (33631019742665028583009349010742418755946825628490222099150934645565686077010398551968784838503161913647350446582805956629063899977655407375877052350113845235 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanH0) + ((q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanP6) / (13 : Rat))) = N3.frac (33631019742665028583009349010742418755946825628490222099150934645565686077010398551968784838503161913647350446582805956629063899977655407375877052350113845235) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((168167449 : Int) * 1099511627776 - (10762716735 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G038082F04AtanUp - q11EdgeS000G038082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((33631019742665028583009349010742418755946825628490222099150934645565686077010398551968784838503161913647350446582805956629063899977655407375877052350113845235 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanH0) + ((q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G038082F04AtanUp - q11EdgeS000G038082F04AtanDown)) = N3.frac (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082F04AtanSeries.lo = N3.frac (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c220a8741fc5468c
  have hBridge52 : q11EdgeS000G038082F04AtanSeries.hi = N3.frac (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc98b529658c5391
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanH0) - ((q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanP6) / (13 : Rat))) = q11EdgeS000G038082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanH0) + ((q11EdgeS000G038082F04AtanDown * q11EdgeS000G038082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G038082F04AtanUp - q11EdgeS000G038082F04AtanDown)) = q11EdgeS000G038082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8400186ee5701c91 : q11EdgeS000G038082F04AtanShifted.lo = N3.frac (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_571b5e42c01ea27a : q11EdgeS000G038082F04AtanShifted.hi = N3.frac (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanShifted_exact : atanS q11EdgeS000G038082F04AtanReduced = q11EdgeS000G038082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082F04AtanReduced q11EdgeS000G038082F04AtanRatio q11EdgeS000G038082F04AtanIndex q11EdgeS000G038082F04AtanSeries q11EdgeS000G038082F04AtanShifted
    q11EdgeS000G038082F04AtanIndex_exact q11EdgeS000G038082F04AtanRatio_exact q11EdgeS000G038082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F04AtanSeries.lo = N3.frac (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c220a8741fc5468c
  have hBridge5 : q11EdgeS000G038082F04AtanSeries.hi = N3.frac (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bc98b529658c5391
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082F04AtanSeries.lo) = N3.frac (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082F04AtanSeries.hi) = N3.frac (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082F04AtanShifted.lo = N3.frac (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8400186ee5701c91
  have hBridge17 : q11EdgeS000G038082F04AtanShifted.hi = N3.frac (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_571b5e42c01ea27a
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082F04AtanSeries.lo) = q11EdgeS000G038082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082F04AtanSeries.hi) = q11EdgeS000G038082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_921c25430d0ec732 : q11EdgeS000G038082F04AtanPositive.lo = N3.frac (511489873322511026252638394978374666918645920421791781586200410472424306767679817191322081337107784102118408688520065712573440258178118534807850392437202607660279659547906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8aa3862d2a13db5 : q11EdgeS000G038082F04AtanPositive.hi = N3.frac (511489873322809037108889679422439352032894803486647624163988999878148554059099923453795072011073931404588296175850460243201325857974168133536339512986152060162241034383732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082F04AtanPositive_exact : atanP q11EdgeS000G038082F04AtanMagnitude = q11EdgeS000G038082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082F04AtanMagnitude q11EdgeS000G038082F04AtanReduced q11EdgeS000G038082F04AtanShifted q11EdgeS000G038082F04AtanPositive
    q11EdgeS000G038082F04AtanReduced_exact q11EdgeS000G038082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F04AtanMagnitude = N3.frac (2159435968438727235709) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (1 : Int) * 21137928012500000000 < (2159435968438727235709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2138298040426227235708 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082F04AtanShifted.lo = N3.frac (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8400186ee5701c91
  have hBridge24 : q11EdgeS000G038082F04AtanShifted.hi = N3.frac (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_571b5e42c01ea27a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (33631019745789898881875657234355397582969785100544568839958570767575702193595395662527370224243588322813905909713792714681591929495998831030844625941710311411 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (511489873322511026252638394978374666918645920421791781586200410472424306767679817191322081337107784102118408688520065712573440258178118534807850392437202607660279659547906173 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082F04AtanShifted.hi) = N3.frac (511489873322511026252638394978374666918645920421791781586200410472424306767679817191322081337107784102118408688520065712573440258178118534807850392437202607660279659547906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (33631019742665028583009345006636535811125623764102955497702853359217240702123747026350405351248953854903963991319524985035618241835754637905500320223649001485 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (511489873322809037108889679422439352032894803486647624163988999878148554059099923453795072011073931404588296175850460243201325857974168133536339512986152060162241034383732611 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082F04AtanShifted.lo) = N3.frac (511489873322809037108889679422439352032894803486647624163988999878148554059099923453795072011073931404588296175850460243201325857974168133536339512986152060162241034383732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082F04AtanPositive.lo = N3.frac (511489873322511026252638394978374666918645920421791781586200410472424306767679817191322081337107784102118408688520065712573440258178118534807850392437202607660279659547906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_921c25430d0ec732
  have hBridge46 : q11EdgeS000G038082F04AtanPositive.hi = N3.frac (511489873322809037108889679422439352032894803486647624163988999878148554059099923453795072011073931404588296175850460243201325857974168133536339512986152060162241034383732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8aa3862d2a13db5
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (511489873322511026252638394978374666918645920421791781586200410472424306767679817191322081337107784102118408688520065712573440258178118534807850392437202607660279659547906173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (511489873322511026252638394978374666918645920421791781586200410472424306767679817191322081337107784102118408688520065712573440258178118534807850392437202607660279659547906173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082F04AtanShifted.hi) = q11EdgeS000G038082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (511489873322809037108889679422439352032894803486647624163988999878148554059099923453795072011073931404588296175850460243201325857974168133536339512986152060162241034383732611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (511489873322809037108889679422439352032894803486647624163988999878148554059099923453795072011073931404588296175850460243201325857974168133536339512986152060162241034383732611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082F04AtanShifted.lo) = q11EdgeS000G038082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082F04AtanValue_exact : atanI q11EdgeS000G038082F04AtanArgument = q11EdgeS000G038082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082F04AtanArgument q11EdgeS000G038082F04AtanMagnitude q11EdgeS000G038082F04AtanPositive q11EdgeS000G038082F04AtanValue
    q11EdgeS000G038082F04AtanMagnitude_exact q11EdgeS000G038082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F04AtanArgument = N3.frac (2159435968438727235709) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (0 : Int) * 21137928012500000000 ≤ (2159435968438727235709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2159435968438727235709 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082F04AtanPositive.lo = N3.frac (511489873322511026252638394978374666918645920421791781586200410472424306767679817191322081337107784102118408688520065712573440258178118534807850392437202607660279659547906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_921c25430d0ec732
  have hBridge10 : q11EdgeS000G038082F04AtanPositive.hi = N3.frac (511489873322809037108889679422439352032894803486647624163988999878148554059099923453795072011073931404588296175850460243201325857974168133536339512986152060162241034383732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c8aa3862d2a13db5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1716346453174 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (511489873322511026252638394978374666918645920421791781586200410472424306767679817191322081337107784102118408688520065712573440258178118534807850392437202607660279659547906173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 239887537485737214064888859971818258930539740080031789176935512696416859499100834576514957601100574912025429094817192667737408419066512414077120432135632888901416527748661248 rfl
  have hInt13 : (511489873322511026252638394978374666918645920421791781586200410472424306767679817191322081337107784102118408688520065712573440258178118534807850392437202607660279659547906173 : Int) * 1099511627776 < ((1716346453174 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 87778862364666587123431428680624416206346128728878996250341953250006133521007088367300378640722431218778327986351570440285238961176615430561065179560904711098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G038082F04AtanPositive.lo) = N3.frac (1716346453174) 1099511627776 := root129_rdn_cert (1716346453174 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1716346453176 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (511489873322809037108889679422439352032894803486647624163988999878148554059099923453795072011073931404588296175850460243201325857974168133536339512986152060162241034383732611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 239887539287102717260917723124041534023181122759460843636433678331673941785562390800085547817334985199438339104602412728579348951216077369321038027614642367319828135344603135 rfl
  have hInt17 : (511489873322809037108889679422439352032894803486647624163988999878148554059099923453795072011073931404588296175850460243201325857974168133536339512986152060162241034383732611 : Int) * 1099511627776 ≤ (1716346453176 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 87778860563301083927402565528401141113704746049449941790843787614749051234545532143729788424488020931365417976566350379443298429027050475317147584081895232680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G038082F04AtanPositive.hi) = N3.frac (1716346453176) 1099511627776 := root129_rup_cert (1716346453176 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082F04AtanValue.lo = N3.frac (858173226587) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G038082F04AtanValue.hi = N3.frac (214543306647) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716346453174 : Int) * 549755813888 = (858173226587 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082F04AtanPositive.lo) = q11EdgeS000G038082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716346453176 : Int) * 137438953472 = (214543306647 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082F04AtanPositive.hi) = q11EdgeS000G038082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082F04 : EV := ⟨⟨((899040905549 : Rat) / 137438953472), ((7192327244621 : Rat) / 1099511627776)⟩, ⟨((4248894859971 : Rat) / 2199023255552), ((4248894860037 : Rat) / 2199023255552)⟩, ⟨((858173226587 : Rat) / 549755813888), ((214543306647 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G038082F04AtU_exact : edge q11EdgeS000G038082F04U q11EdgeS000G038082Y = q11EdgeS000G038082F04 := by
  refine q11Edge082_exact q11EdgeS000G038082F04U q11EdgeS000G038082Y q11EdgeS000G038082F04LogArgument q11EdgeS000G038082F04AtanArgument q11EdgeS000G038082F04LogValue q11EdgeS000G038082F04AtanValue q11EdgeS000G038082F04
    q11EdgeS000G038082F04LogArgument_exact q11EdgeS000G038082F04AtanArgument_exact q11EdgeS000G038082F04LogValue_exact q11EdgeS000G038082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082F04U = N3.frac (2159435968438727235709) (312772648958280205000) := rfl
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
  have hInt18 : (0 : Int) * 312772648958280205000 ≤ (2159435968438727235709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2159435968438727235709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082F04LogValue.lo = N3.frac (4248894859971) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G038082F04LogValue.hi = N3.frac (4248894860037) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4248894859971 : Int) * (2199023255552 : Int) = (4248894859971 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.lo) = N3.frac (4248894859971) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4248894860037 : Int) * (2199023255552 : Int) = (4248894860037 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.hi) = N3.frac (4248894860037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082F04AtanValue.lo = N3.frac (858173226587) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G038082F04AtanValue.hi = N3.frac (214543306647) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4248894859971 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049871604419 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049871604419) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2159435968438727235709 : Int) * (2049871604419 : Int) * (687794328759860197826137948160000 : Int) = (4426566473263590845157120618998071 : Int) * 312772648958280205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.lo) - (1 : Rat))) = N3.frac (4426566473263590845157120618998071) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (858173226587 : Int) * (1074678638687281559103340544 : Int) = (113375024286567856677109375 : Int) * 62554529791656041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082F04AtanValue.lo) = N3.frac (113375024286567856677109375) (1074678638687281559103340544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4426566473263590845157120618998071 : Int) * 1074678638687281559103340544 + (113375024286567856677109375 : Int) * 687794328759860197826137948160000) * (687794328759860197826137948160000 : Int) = (4499126488806994273430470618998071 : Int) * 687794328759860197826137948160000 * 1074678638687281559103340544 := rfl
  have hBridge57 : ((q11EdgeS000G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F04AtanValue.lo)) = N3.frac (4499126488806994273430470618998071) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4248894860037 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049871604485 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.hi) - (1 : Rat)) = N3.frac (2049871604485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137558865751972039565227589632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2159435968438727235709 : Int) * (2049871604485 : Int) * (137558865751972039565227589632000 : Int) = (885313294681222723814815323310973 : Int) * 312772648958280205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.hi) - (1 : Rat))) = N3.frac (885313294681222723814815323310973) (137558865751972039565227589632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268669659671820389775835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (214543306647 : Int) * (268669659671820389775835136 : Int) = (28343756071674992181796875 : Int) * 62554529791656041 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082F04AtanValue.hi) = N3.frac (28343756071674992181796875) (268669659671820389775835136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137558865751972039565227589632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268669659671820389775835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137558865751972039565227589632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((885313294681222723814815323310973 : Int) * 268669659671820389775835136 + (28343756071674992181796875 : Int) * 137558865751972039565227589632000) * (137558865751972039565227589632000 : Int) = (899825297789920319811895323310973 : Int) * 137558865751972039565227589632000 * 268669659671820389775835136 := rfl
  have hBridge77 : ((q11EdgeS000G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F04AtanValue.hi)) = N3.frac (899825297789920319811895323310973) (137558865751972039565227589632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687794328759860197826137948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7192327244392 : Int) * 687794328759860197826137948160000 ≤ (4499126488806994273430470618998071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 447106543420440451037608695300096 rfl
  have hInt80 : (4499126488806994273430470618998071 : Int) * 1099511627776 < ((7192327244392 : Int)+1) * 687794328759860197826137948160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240687785339419746788529252859903 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F04AtanValue.lo))) = N3.frac (7192327244392) 1099511627776 := root129_rdn_cert (7192327244392 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137558865751972039565227589632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7192327244621 : Int)-1) * 137558865751972039565227589632000 < (899825297789920319811895323310973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85682464260556560243081292546047 rfl
  have hInt84 : (899825297789920319811895323310973 : Int) * 1099511627776 ≤ (7192327244621 : Int) * 137558865751972039565227589632000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51876401491415479322146297085952 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F04AtanValue.hi))) = N3.frac (7192327244621) 1099511627776 := root129_rup_cert (7192327244621 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082F04.g.lo = N3.frac (899040905549) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7192327244392 : Int) * 137438953472 = (899040905549 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F04AtanValue.lo))) = q11EdgeS000G038082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082F04.g.hi = N3.frac (7192327244621) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7192327244621 : Int) * 1099511627776 = (7192327244621 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082F04AtanValue.hi))) = q11EdgeS000G038082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082F04.l.lo = N3.frac (4248894859971) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4248894859971 : Int) * 2199023255552 = (4248894859971 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.lo) = q11EdgeS000G038082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082F04.l.hi = N3.frac (4248894860037) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4248894860037 : Int) * 2199023255552 = (4248894860037 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082F04LogValue.hi) = q11EdgeS000G038082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082F04.a.lo = N3.frac (858173226587) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (858173226587 : Int) * 549755813888 = (858173226587 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G038082F04AtanValue.lo = q11EdgeS000G038082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082F04.a.hi = N3.frac (214543306647) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (214543306647 : Int) * 137438953472 = (214543306647 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G038082F04AtanValue.hi = q11EdgeS000G038082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082F04_exact : edge (q11EdgeS000G038082X + frequencyEdge 4) q11EdgeS000G038082Y = q11EdgeS000G038082F04 := by
  rw [q11EdgeS000G038082F04U_exact]
  exact q11EdgeS000G038082F04AtU_exact

end Li2Lean.P0.Q11Data
end
