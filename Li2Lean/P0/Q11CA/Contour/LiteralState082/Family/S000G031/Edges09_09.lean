/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G031.Coordinates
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
def q11EdgeS000G031082F00U : Rat := ((14533021315159096671549 : Rat) / 5002919711718401005000)
def q11EdgeS000G031082F00LogArgument : Rat := ((211285264847980973414162153884767970386059401 : Rat) / 25029205641900528618149519113985010025000000)
def q11EdgeS000G031082F00AtanArgument : Rat := ((14533021315159096671549 : Rat) / 276688093550000000000)
theorem q11EdgeS000G031082F00U_exact : q11EdgeS000G031082X + frequencyEdge 0 = q11EdgeS000G031082F00U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 2 + (1 : Int) * 5002919711718401005000) * (5002919711718401005000 : Int) = (14533021315159096671549 : Int) * 5002919711718401005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G031082X + frequencyEdge 0) = N3.frac (14533021315159096671549) (5002919711718401005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082F00U = N3.frac (14533021315159096671549) (5002919711718401005000) := rfl
  have hInt9 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14533021315159096671549 : Int) * 5002919711718401005000 = (14533021315159096671549 : Int) * 5002919711718401005000 := rfl
  have hBridge12 : (q11EdgeS000G031082X + frequencyEdge 0) = q11EdgeS000G031082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082F00LogArgument_exact : q11EdgeS000G031082F00U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082F00LogArgument := by
  have hBridge1 : q11EdgeS000G031082F00U = N3.frac (14533021315159096671549) (5002919711718401005000) := rfl
  have hInt2 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14533021315159096671549 : Int) * (14533021315159096671549 : Int) * (25029205641900528618149519113985010025000000 : Int) = (211208708546868639862559653884767970386059401 : Int) * 5002919711718401005000 * 5002919711718401005000 := rfl
  have hBridge6 : (q11EdgeS000G031082F00U * q11EdgeS000G031082F00U) = N3.frac (211208708546868639862559653884767970386059401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00U ^ 2) = (q11EdgeS000G031082F00U * q11EdgeS000G031082F00U) := pow_two q11EdgeS000G031082F00U
  have hBridge8 : (q11EdgeS000G031082F00U ^ 2) = N3.frac (211208708546868639862559653884767970386059401) (25029205641900528618149519113985010025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt10 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55337618710000000 : Int) * (55337618710000000 : Int) * (1001168225676021144725980764559400401 : Int) = (3062252044493342064100000000000000 : Int) * 1000583942343680201 * 1000583942343680201 := rfl
  have hBridge14 : (q11EdgeS000G031082Y * q11EdgeS000G031082Y) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G031082Y ^ 2) = (q11EdgeS000G031082Y * q11EdgeS000G031082Y) := pow_two q11EdgeS000G031082Y
  have hBridge16 : (q11EdgeS000G031082Y ^ 2) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := hBridge15.trans hBridge14
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211208708546868639862559653884767970386059401 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 25029205641900528618149519113985010025000000) * (25029205641900528618149519113985010025000000 : Int) = (211285264847980973414162153884767970386059401 : Int) * 25029205641900528618149519113985010025000000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082F00U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (211285264847980973414162153884767970386059401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082F00LogArgument = N3.frac (211285264847980973414162153884767970386059401) (25029205641900528618149519113985010025000000) := rfl
  have hInt23 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211285264847980973414162153884767970386059401 : Int) * 25029205641900528618149519113985010025000000 = (211285264847980973414162153884767970386059401 : Int) * 25029205641900528618149519113985010025000000 := rfl
  have hBridge26 : ((q11EdgeS000G031082F00U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082F00AtanArgument_exact : q11EdgeS000G031082F00U / q11EdgeS000G031082Y = q11EdgeS000G031082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G031082F00U = N3.frac (14533021315159096671549) (5002919711718401005000) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14533021315159096671549 : Int) * 1000583942343680201 * (276688093550000000000 : Int) = (14533021315159096671549 : Int) * 5002919711718401005000 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082F00U / q11EdgeS000G031082Y) = N3.frac (14533021315159096671549) (276688093550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082F00AtanArgument = N3.frac (14533021315159096671549) (276688093550000000000) := rfl
  have hInt10 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14533021315159096671549 : Int) * 276688093550000000000 = (14533021315159096671549 : Int) * 276688093550000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082F00U / q11EdgeS000G031082Y) = q11EdgeS000G031082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082F00LogK : Int := 3
def q11EdgeS000G031082F00LogDown : Rat := ((290049413675 : Rat) / 274877906944)
def q11EdgeS000G031082F00LogUp : Rat := ((1160197654701 : Rat) / 1099511627776)
def q11EdgeS000G031082F00LogY : Rat := ((15171506731 : Rat) / 564927320619)
theorem q11EdgeS000G031082F00LogK_exact : logRed q11EdgeS000G031082F00LogArgument = q11EdgeS000G031082F00LogK := by
  have hBridge1 : q11EdgeS000G031082F00LogArgument = N3.frac (211285264847980973414162153884767970386059401) (25029205641900528618149519113985010025000000) := rfl
  have hInt2 : (25029205641900528618149519113985010025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4444218483769719284398502785982200516699399 : Int) * 211285264847980973414162153884767970386059401 + (37516087918253132839442107555412583135748019 : Int) * 25029205641900528618149519113985010025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082F00LogArgument.num = (211285264847980973414162153884767970386059401 : Int) ∧ q11EdgeS000G031082F00LogArgument.den = (25029205641900528618149519113985010025000000 : Nat) := N3.canonical hInt2 (-4444218483769719284398502785982200516699399) (37516087918253132839442107555412583135748019) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211285264847980973414162153884767970386059401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211285264847980973414162153884767970386059401 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211285264847980973414162153884767970386059401 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25029205641900528618149519113985010025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25029205641900528618149519113985010025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25029205641900528618149519113985010025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200233645135204228945196152911880080200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211285264847980973414162153884767970386059401 : Int) * 1 * (200233645135204228945196152911880080200000000 : Int) = (211285264847980973414162153884767970386059401 : Int) * 25029205641900528618149519113985010025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082F00LogArgument / pow2z (3 : Int)) = N3.frac (211285264847980973414162153884767970386059401) (200233645135204228945196152911880080200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200233645135204228945196152911880080200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200233645135204228945196152911880080199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211285264847980973414162153884767970386059401 : Int) * 3 ≤ (4 : Int) * 200233645135204228945196152911880080200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167078785996873995538298149993216409641821797 rfl
  have hBridge42 : (q11EdgeS000G031082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200233645135204228945196152911880080200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200233645135204228945196152911880080199999999 rfl
  have hInt45 : (2 : Int) * 200233645135204228945196152911880080200000000 ≤ (211285264847980973414162153884767970386059401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233388504273534462352094155830543750758178203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G031082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G031082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211285264847980973414162153884767970386059401 : Int) - (Nat.log2 25029205641900528618149519113985010025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G031082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G031082F00LogDown_exact : rdn (q11EdgeS000G031082F00LogArgument / pow2z q11EdgeS000G031082F00LogK) = q11EdgeS000G031082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G031082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G031082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F00LogArgument = N3.frac (211285264847980973414162153884767970386059401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200233645135204228945196152911880080200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211285264847980973414162153884767970386059401 : Int) * 1 * (200233645135204228945196152911880080200000000 : Int) = (211285264847980973414162153884767970386059401 : Int) * 25029205641900528618149519113985010025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F00LogArgument / pow2z q11EdgeS000G031082F00LogK) = N3.frac (211285264847980973414162153884767970386059401) (200233645135204228945196152911880080200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200233645135204228945196152911880080200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160197654700 : Int) * 200233645135204228945196152911880080200000000 ≤ (211285264847980973414162153884767970386059401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190822437943978589229588235556028191737522176 rfl
  have hInt18 : (211285264847980973414162153884767970386059401 : Int) * 1099511627776 < ((1160197654700 : Int)+1) * 200233645135204228945196152911880080200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9411207191225639715607917355851888462477823 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082F00LogArgument / pow2z q11EdgeS000G031082F00LogK)) = N3.frac (1160197654700) 1099511627776 := root129_rdn_cert (1160197654700 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082F00LogDown = N3.frac (290049413675) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160197654700 : Int) * 274877906944 = (290049413675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082F00LogArgument / pow2z q11EdgeS000G031082F00LogK)) = q11EdgeS000G031082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082F00LogUp_exact : rup (q11EdgeS000G031082F00LogArgument / pow2z q11EdgeS000G031082F00LogK) = q11EdgeS000G031082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G031082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G031082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F00LogArgument = N3.frac (211285264847980973414162153884767970386059401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200233645135204228945196152911880080200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211285264847980973414162153884767970386059401 : Int) * 1 * (200233645135204228945196152911880080200000000 : Int) = (211285264847980973414162153884767970386059401 : Int) * 25029205641900528618149519113985010025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F00LogArgument / pow2z q11EdgeS000G031082F00LogK) = N3.frac (211285264847980973414162153884767970386059401) (200233645135204228945196152911880080200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200233645135204228945196152911880080200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160197654701 : Int)-1) * 200233645135204228945196152911880080200000000 < (211285264847980973414162153884767970386059401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190822437943978589229588235556028191737522175 rfl
  have hInt18 : (211285264847980973414162153884767970386059401 : Int) * 1099511627776 ≤ (1160197654701 : Int) * 200233645135204228945196152911880080200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9411207191225639715607917355851888462477824 rfl
  have hBridge19 : (rup (q11EdgeS000G031082F00LogArgument / pow2z q11EdgeS000G031082F00LogK)) = N3.frac (1160197654701) 1099511627776 := root129_rup_cert (1160197654701 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082F00LogUp = N3.frac (1160197654701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160197654701 : Int) * 1099511627776 = (1160197654701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082F00LogArgument / pow2z q11EdgeS000G031082F00LogK)) = q11EdgeS000G031082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082F00LogY_exact : logCoordinate q11EdgeS000G031082F00LogDown = q11EdgeS000G031082F00LogY := by
  have hBridge1 : q11EdgeS000G031082F00LogDown = N3.frac (290049413675) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((290049413675 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (15171506731 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082F00LogDown - (1 : Rat)) = N3.frac (15171506731) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((290049413675 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (564927320619 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082F00LogDown + (1 : Rat)) = N3.frac (564927320619) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15171506731 : Int) * 274877906944 * (564927320619 : Int) = (15171506731 : Int) * 274877906944 * (564927320619 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082F00LogDown - (1 : Rat)) / (q11EdgeS000G031082F00LogDown + (1 : Rat))) = N3.frac (15171506731) (564927320619) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082F00LogDown = ((q11EdgeS000G031082F00LogDown - (1 : Rat)) / (q11EdgeS000G031082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082F00LogDown = N3.frac (15171506731) (564927320619) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt23 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15171506731 : Int) * 564927320619 = (15171506731 : Int) * 564927320619 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082F00LogDown = q11EdgeS000G031082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082F00LogH0 : Rat := ((1274943541934024539310750162835590016484342807765597992538231671617625139925041453449551676589410938595068256782337620012 : Rat) / 1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385)
def q11EdgeS000G031082F00LogH1 : Rat := ((1331889184726590940864075848497291587741363880743827132399644480221329290453787344039255720136107 : Rat) / 3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785)
def q11EdgeS000G031082F00LogH2 : Rat := ((2504205672900737792047077049782184055695934802317026783874333653238295392 : Rat) / 12514577704825775976579947357680414639082137824595760473988181923755678185)
def q11EdgeS000G031082F00LogH3 : Rat := ((1121002789328417958232260654615031814222359997191 : Rat) / 7842617575959920281241223718799467960691906137917)
def q11EdgeS000G031082F00LogH4 : Rat := ((390293691660865072525780 : Rat) / 3510571653399386647974771)
def q11EdgeS000G031082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082F00LogP1 : Rat := ((230174616488778306361 : Rat) / 319142877581762422543161)
def q11EdgeS000G031082F00LogP2 : Rat := ((52980354075756174190451297521127573062321 : Rat) / 101852176311167795860275632711681402086907871921)
def q11EdgeS000G031082F00LogP3 : Rat := ((12194732680826860039470444584824976477263333020155544683723881 : Rat) / 32505396635911106432675187942027051010602955388560416815553719282482281)
def q11EdgeS000G031082F00LogP4 : Rat := ((2806917917992493858330544252831321903349576212962858695644539966498711957749907041 : Rat) / 10373865819321210315811127483465232028886725230633102372011963351613694418700404685836940230241)
def q11EdgeS000G031082F00LogP5 : Rat := ((646081255289402350774306861651954122690133517513469016831321186339593701471909186994849407905168987801 : Rat) / 3310745389225258557496042855272858414849242750176310950303187054764088359277300251919157654524533098335120096099931801)
def q11EdgeS000G031082F00LogP6 : Rat := ((148711505156826656690916338470261410631761644116947067672239808891041398109399230305714461678938577008336002170873449702161 : Rat) / 1056600810457901075167443931289179464776088568161297410602804265828586682638199309558190106772648547513087362105652271467702722102317078962961)
theorem q11EdgeS000G031082F00LogH6_exact : hsum (q11EdgeS000G031082F00LogY ^ 2) 6 0 = q11EdgeS000G031082F00LogH6 := by
  have hBridge1 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt2 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge6 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge8 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082F00LogH5_exact : hsum (q11EdgeS000G031082F00LogY ^ 2) 5 1 = q11EdgeS000G031082F00LogH5 := by
  have hBridge1 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt2 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge6 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge8 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (230174616488778306361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 319142877581762422543161 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH6)) = q11EdgeS000G031082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F00LogY ^ 2) 5 0 q11EdgeS000G031082F00LogH6 q11EdgeS000G031082F00LogH5 q11EdgeS000G031082F00LogH6_exact hBridge32
theorem q11EdgeS000G031082F00LogH4_exact : hsum (q11EdgeS000G031082F00LogY ^ 2) 4 2 = q11EdgeS000G031082F00LogH4 := by
  have hBridge1 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt2 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge6 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge8 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F00LogH4 = N3.frac (390293691660865072525780) (3510571653399386647974771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3510571653399386647974771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (230174616488778306361 : Int) * (1 : Int) * (3510571653399386647974771 : Int) = (230174616488778306361 : Int) * 319142877581762422543161 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH5) = N3.frac (230174616488778306361) (3510571653399386647974771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3510571653399386647974771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3510571653399386647974771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3510571653399386647974771 + (230174616488778306361 : Int) * 9) * (3510571653399386647974771 : Int) = (390293691660865072525780 : Int) * 9 * 3510571653399386647974771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH5)) = N3.frac (390293691660865072525780) (3510571653399386647974771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3510571653399386647974771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3510571653399386647974771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (390293691660865072525780 : Int) * 3510571653399386647974771 = (390293691660865072525780 : Int) * 3510571653399386647974771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH5)) = q11EdgeS000G031082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F00LogY ^ 2) 4 1 q11EdgeS000G031082F00LogH5 q11EdgeS000G031082F00LogH4 q11EdgeS000G031082F00LogH5_exact hBridge32
theorem q11EdgeS000G031082F00LogH3_exact : hsum (q11EdgeS000G031082F00LogY ^ 2) 3 3 = q11EdgeS000G031082F00LogH3 := by
  have hBridge1 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt2 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge6 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge8 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F00LogH3 = N3.frac (1121002789328417958232260654615031814222359997191) (7842617575959920281241223718799467960691906137917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F00LogH4 = N3.frac (390293691660865072525780) (3510571653399386647974771) := rfl
  have hInt19 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3510571653399386647974771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1120373939422845754463031959828495422955986591131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (230174616488778306361 : Int) * (390293691660865072525780 : Int) * (1120373939422845754463031959828495422955986591131 : Int) = (89835700796029109889813540933770180910486580 : Int) * 319142877581762422543161 * 3510571653399386647974771 := rfl
  have hBridge23 : ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH4) = N3.frac (89835700796029109889813540933770180910486580) (1120373939422845754463031959828495422955986591131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1120373939422845754463031959828495422955986591131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7842617575959920281241223718799467960691906137917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1120373939422845754463031959828495422955986591131 + (89835700796029109889813540933770180910486580 : Int) * 7) * (7842617575959920281241223718799467960691906137917 : Int) = (1121002789328417958232260654615031814222359997191 : Int) * 7 * 1120373939422845754463031959828495422955986591131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH4)) = N3.frac (1121002789328417958232260654615031814222359997191) (7842617575959920281241223718799467960691906137917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7842617575959920281241223718799467960691906137917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7842617575959920281241223718799467960691906137917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1121002789328417958232260654615031814222359997191 : Int) * 7842617575959920281241223718799467960691906137917 = (1121002789328417958232260654615031814222359997191 : Int) * 7842617575959920281241223718799467960691906137917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH4)) = q11EdgeS000G031082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F00LogY ^ 2) 3 2 q11EdgeS000G031082F00LogH4 q11EdgeS000G031082F00LogH3 q11EdgeS000G031082F00LogH4_exact hBridge32
theorem q11EdgeS000G031082F00LogH2_exact : hsum (q11EdgeS000G031082F00LogY ^ 2) 2 4 = q11EdgeS000G031082F00LogH2 := by
  have hBridge1 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt2 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge6 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge8 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F00LogH2 = N3.frac (2504205672900737792047077049782184055695934802317026783874333653238295392) (12514577704825775976579947357680414639082137824595760473988181923755678185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F00LogH3 = N3.frac (1121002789328417958232260654615031814222359997191) (7842617575959920281241223718799467960691906137917) := rfl
  have hInt19 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7842617575959920281241223718799467960691906137917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2502915540965155195315989471536082927816427564919152094797636384751135637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (230174616488778306361 : Int) * (1121002789328417958232260654615031814222359997191 : Int) * (2502915540965155195315989471536082927816427564919152094797636384751135637 : Int) = (258026387116519346217515649220225575901447479574937815339453697431951 : Int) * 319142877581762422543161 * 7842617575959920281241223718799467960691906137917 := rfl
  have hBridge23 : ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH3) = N3.frac (258026387116519346217515649220225575901447479574937815339453697431951) (2502915540965155195315989471536082927816427564919152094797636384751135637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2502915540965155195315989471536082927816427564919152094797636384751135637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12514577704825775976579947357680414639082137824595760473988181923755678185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2502915540965155195315989471536082927816427564919152094797636384751135637 + (258026387116519346217515649220225575901447479574937815339453697431951 : Int) * 5) * (12514577704825775976579947357680414639082137824595760473988181923755678185 : Int) = (2504205672900737792047077049782184055695934802317026783874333653238295392 : Int) * 5 * 2502915540965155195315989471536082927816427564919152094797636384751135637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH3)) = N3.frac (2504205672900737792047077049782184055695934802317026783874333653238295392) (12514577704825775976579947357680414639082137824595760473988181923755678185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12514577704825775976579947357680414639082137824595760473988181923755678185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12514577704825775976579947357680414639082137824595760473988181923755678185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2504205672900737792047077049782184055695934802317026783874333653238295392 : Int) * 12514577704825775976579947357680414639082137824595760473988181923755678185 = (2504205672900737792047077049782184055695934802317026783874333653238295392 : Int) * 12514577704825775976579947357680414639082137824595760473988181923755678185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH3)) = q11EdgeS000G031082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F00LogY ^ 2) 2 3 q11EdgeS000G031082F00LogH3 q11EdgeS000G031082F00LogH2 q11EdgeS000G031082F00LogH3_exact hBridge32
theorem q11EdgeS000G031082F00LogH1_exact : hsum (q11EdgeS000G031082F00LogY ^ 2) 1 5 = q11EdgeS000G031082F00LogH1 := by
  have hBridge1 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt2 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge6 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge8 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F00LogH1 = N3.frac (1331889184726590940864075848497291587741363880743827132399644480221329290453787344039255720136107) (3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F00LogH2 = N3.frac (2504205672900737792047077049782184055695934802317026783874333653238295392) (12514577704825775976579947357680414639082137824595760473988181923755678185) := rfl
  have hInt19 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12514577704825775976579947357680414639082137824595760473988181923755678185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (230174616488778306361 : Int) * (2504205672900737792047077049782184055695934802317026783874333653238295392 : Int) * (3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785 : Int) = (576404580368950334981154785920144034234142812578994658109183430905173387235409356848390588512 : Int) * 319142877581762422543161 * 12514577704825775976579947357680414639082137824595760473988181923755678185 := rfl
  have hBridge23 : ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH2) = N3.frac (576404580368950334981154785920144034234142812578994658109183430905173387235409356848390588512) (3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785 + (576404580368950334981154785920144034234142812578994658109183430905173387235409356848390588512 : Int) * 3) * (3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785 : Int) = (1331889184726590940864075848497291587741363880743827132399644480221329290453787344039255720136107 : Int) * 3 * 3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH2)) = N3.frac (1331889184726590940864075848497291587741363880743827132399644480221329290453787344039255720136107) (3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1331889184726590940864075848497291587741363880743827132399644480221329290453787344039255720136107 : Int) * 3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785 = (1331889184726590940864075848497291587741363880743827132399644480221329290453787344039255720136107 : Int) * 3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH2)) = q11EdgeS000G031082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F00LogY ^ 2) 1 4 q11EdgeS000G031082F00LogH2 q11EdgeS000G031082F00LogH1 q11EdgeS000G031082F00LogH2_exact hBridge32
theorem q11EdgeS000G031082F00LogH0_exact : hsum (q11EdgeS000G031082F00LogY ^ 2) 0 6 = q11EdgeS000G031082F00LogH0 := by
  have hBridge1 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt2 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge6 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge8 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F00LogH0 = N3.frac (1274943541934024539310750162835590016484342807765597992538231671617625139925041453449551676589410938595068256782337620012) (1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F00LogH1 = N3.frac (1331889184726590940864075848497291587741363880743827132399644480221329290453787344039255720136107) (3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785) := rfl
  have hInt19 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (230174616488778306361 : Int) * (1331889184726590940864075848497291587741363880743827132399644480221329290453787344039255720136107 : Int) * (1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385 : Int) = (306567082299994674773663555539526767384348947718276671504655533451121603280856460675979597465695736047019783863876627 : Int) * 319142877581762422543161 * 3993938340438665971587284081134114331121389213793744413224605890371272351199655804047221988642785 := rfl
  have hBridge23 : ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH1) = N3.frac (306567082299994674773663555539526767384348947718276671504655533451121603280856460675979597465695736047019783863876627) (1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385 + (306567082299994674773663555539526767384348947718276671504655533451121603280856460675979597465695736047019783863876627 : Int) * 1) * (1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385 : Int) = (1274943541934024539310750162835590016484342807765597992538231671617625139925041453449551676589410938595068256782337620012 : Int) * 1 * 1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH1)) = N3.frac (1274943541934024539310750162835590016484342807765597992538231671617625139925041453449551676589410938595068256782337620012) (1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1274943541934024539310750162835590016484342807765597992538231671617625139925041453449551676589410938595068256782337620012 : Int) * 1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385 = (1274943541934024539310750162835590016484342807765597992538231671617625139925041453449551676589410938595068256782337620012 : Int) * 1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082F00LogY ^ 2) * q11EdgeS000G031082F00LogH1)) = q11EdgeS000G031082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F00LogY ^ 2) 0 5 q11EdgeS000G031082F00LogH1 q11EdgeS000G031082F00LogH0 q11EdgeS000G031082F00LogH1_exact hBridge32
theorem q11EdgeS000G031082F00LogP0_exact : (q11EdgeS000G031082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082F00LogP0 := by
  have hBridge1 : q11EdgeS000G031082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082F00LogP1_exact : (q11EdgeS000G031082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082F00LogP1 := by
  have hBridge1 : q11EdgeS000G031082F00LogP1 = N3.frac (230174616488778306361) (319142877581762422543161) := rfl
  have hBridge2 : q11EdgeS000G031082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt4 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge8 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge10 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (230174616488778306361 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 1 * 319142877581762422543161 := rfl
  have hBridge15 : (q11EdgeS000G031082F00LogP0 * (q11EdgeS000G031082F00LogY ^ 2)) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (230174616488778306361 : Int) * 319142877581762422543161 = (230174616488778306361 : Int) * 319142877581762422543161 := rfl
  have hBridge19 : (q11EdgeS000G031082F00LogP0 * (q11EdgeS000G031082F00LogY ^ 2)) = q11EdgeS000G031082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F00LogY ^ 2) 0 q11EdgeS000G031082F00LogP0 q11EdgeS000G031082F00LogP1 q11EdgeS000G031082F00LogP0_exact hBridge19
theorem q11EdgeS000G031082F00LogP2_exact : (q11EdgeS000G031082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082F00LogP2 := by
  have hBridge1 : q11EdgeS000G031082F00LogP2 = N3.frac (52980354075756174190451297521127573062321) (101852176311167795860275632711681402086907871921) := rfl
  have hBridge2 : q11EdgeS000G031082F00LogP1 = N3.frac (230174616488778306361) (319142877581762422543161) := rfl
  have hBridge3 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt4 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge8 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge10 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge9.trans hBridge8
  have hInt11 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101852176311167795860275632711681402086907871921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (230174616488778306361 : Int) * (230174616488778306361 : Int) * (101852176311167795860275632711681402086907871921 : Int) = (52980354075756174190451297521127573062321 : Int) * 319142877581762422543161 * 319142877581762422543161 := rfl
  have hBridge15 : (q11EdgeS000G031082F00LogP1 * (q11EdgeS000G031082F00LogY ^ 2)) = N3.frac (52980354075756174190451297521127573062321) (101852176311167795860275632711681402086907871921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101852176311167795860275632711681402086907871921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101852176311167795860275632711681402086907871921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52980354075756174190451297521127573062321 : Int) * 101852176311167795860275632711681402086907871921 = (52980354075756174190451297521127573062321 : Int) * 101852176311167795860275632711681402086907871921 := rfl
  have hBridge19 : (q11EdgeS000G031082F00LogP1 * (q11EdgeS000G031082F00LogY ^ 2)) = q11EdgeS000G031082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F00LogY ^ 2) 1 q11EdgeS000G031082F00LogP1 q11EdgeS000G031082F00LogP2 q11EdgeS000G031082F00LogP1_exact hBridge19
theorem q11EdgeS000G031082F00LogP3_exact : (q11EdgeS000G031082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082F00LogP3 := by
  have hBridge1 : q11EdgeS000G031082F00LogP3 = N3.frac (12194732680826860039470444584824976477263333020155544683723881) (32505396635911106432675187942027051010602955388560416815553719282482281) := rfl
  have hBridge2 : q11EdgeS000G031082F00LogP2 = N3.frac (52980354075756174190451297521127573062321) (101852176311167795860275632711681402086907871921) := rfl
  have hBridge3 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt4 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge8 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge10 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge9.trans hBridge8
  have hInt11 : (101852176311167795860275632711681402086907871921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32505396635911106432675187942027051010602955388560416815553719282482281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52980354075756174190451297521127573062321 : Int) * (230174616488778306361 : Int) * (32505396635911106432675187942027051010602955388560416815553719282482281 : Int) = (12194732680826860039470444584824976477263333020155544683723881 : Int) * 101852176311167795860275632711681402086907871921 * 319142877581762422543161 := rfl
  have hBridge15 : (q11EdgeS000G031082F00LogP2 * (q11EdgeS000G031082F00LogY ^ 2)) = N3.frac (12194732680826860039470444584824976477263333020155544683723881) (32505396635911106432675187942027051010602955388560416815553719282482281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32505396635911106432675187942027051010602955388560416815553719282482281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32505396635911106432675187942027051010602955388560416815553719282482281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12194732680826860039470444584824976477263333020155544683723881 : Int) * 32505396635911106432675187942027051010602955388560416815553719282482281 = (12194732680826860039470444584824976477263333020155544683723881 : Int) * 32505396635911106432675187942027051010602955388560416815553719282482281 := rfl
  have hBridge19 : (q11EdgeS000G031082F00LogP2 * (q11EdgeS000G031082F00LogY ^ 2)) = q11EdgeS000G031082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F00LogY ^ 2) 2 q11EdgeS000G031082F00LogP2 q11EdgeS000G031082F00LogP3 q11EdgeS000G031082F00LogP2_exact hBridge19
theorem q11EdgeS000G031082F00LogP4_exact : (q11EdgeS000G031082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082F00LogP4 := by
  have hBridge1 : q11EdgeS000G031082F00LogP4 = N3.frac (2806917917992493858330544252831321903349576212962858695644539966498711957749907041) (10373865819321210315811127483465232028886725230633102372011963351613694418700404685836940230241) := rfl
  have hBridge2 : q11EdgeS000G031082F00LogP3 = N3.frac (12194732680826860039470444584824976477263333020155544683723881) (32505396635911106432675187942027051010602955388560416815553719282482281) := rfl
  have hBridge3 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt4 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge8 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge10 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge9.trans hBridge8
  have hInt11 : (32505396635911106432675187942027051010602955388560416815553719282482281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10373865819321210315811127483465232028886725230633102372011963351613694418700404685836940230241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12194732680826860039470444584824976477263333020155544683723881 : Int) * (230174616488778306361 : Int) * (10373865819321210315811127483465232028886725230633102372011963351613694418700404685836940230241 : Int) = (2806917917992493858330544252831321903349576212962858695644539966498711957749907041 : Int) * 32505396635911106432675187942027051010602955388560416815553719282482281 * 319142877581762422543161 := rfl
  have hBridge15 : (q11EdgeS000G031082F00LogP3 * (q11EdgeS000G031082F00LogY ^ 2)) = N3.frac (2806917917992493858330544252831321903349576212962858695644539966498711957749907041) (10373865819321210315811127483465232028886725230633102372011963351613694418700404685836940230241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10373865819321210315811127483465232028886725230633102372011963351613694418700404685836940230241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10373865819321210315811127483465232028886725230633102372011963351613694418700404685836940230241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2806917917992493858330544252831321903349576212962858695644539966498711957749907041 : Int) * 10373865819321210315811127483465232028886725230633102372011963351613694418700404685836940230241 = (2806917917992493858330544252831321903349576212962858695644539966498711957749907041 : Int) * 10373865819321210315811127483465232028886725230633102372011963351613694418700404685836940230241 := rfl
  have hBridge19 : (q11EdgeS000G031082F00LogP3 * (q11EdgeS000G031082F00LogY ^ 2)) = q11EdgeS000G031082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F00LogY ^ 2) 3 q11EdgeS000G031082F00LogP3 q11EdgeS000G031082F00LogP4 q11EdgeS000G031082F00LogP3_exact hBridge19
theorem q11EdgeS000G031082F00LogP5_exact : (q11EdgeS000G031082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082F00LogP5 := by
  have hBridge1 : q11EdgeS000G031082F00LogP5 = N3.frac (646081255289402350774306861651954122690133517513469016831321186339593701471909186994849407905168987801) (3310745389225258557496042855272858414849242750176310950303187054764088359277300251919157654524533098335120096099931801) := rfl
  have hBridge2 : q11EdgeS000G031082F00LogP4 = N3.frac (2806917917992493858330544252831321903349576212962858695644539966498711957749907041) (10373865819321210315811127483465232028886725230633102372011963351613694418700404685836940230241) := rfl
  have hBridge3 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt4 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge8 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge10 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge9.trans hBridge8
  have hInt11 : (10373865819321210315811127483465232028886725230633102372011963351613694418700404685836940230241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3310745389225258557496042855272858414849242750176310950303187054764088359277300251919157654524533098335120096099931801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2806917917992493858330544252831321903349576212962858695644539966498711957749907041 : Int) * (230174616488778306361 : Int) * (3310745389225258557496042855272858414849242750176310950303187054764088359277300251919157654524533098335120096099931801 : Int) = (646081255289402350774306861651954122690133517513469016831321186339593701471909186994849407905168987801 : Int) * 10373865819321210315811127483465232028886725230633102372011963351613694418700404685836940230241 * 319142877581762422543161 := rfl
  have hBridge15 : (q11EdgeS000G031082F00LogP4 * (q11EdgeS000G031082F00LogY ^ 2)) = N3.frac (646081255289402350774306861651954122690133517513469016831321186339593701471909186994849407905168987801) (3310745389225258557496042855272858414849242750176310950303187054764088359277300251919157654524533098335120096099931801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3310745389225258557496042855272858414849242750176310950303187054764088359277300251919157654524533098335120096099931801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3310745389225258557496042855272858414849242750176310950303187054764088359277300251919157654524533098335120096099931801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (646081255289402350774306861651954122690133517513469016831321186339593701471909186994849407905168987801 : Int) * 3310745389225258557496042855272858414849242750176310950303187054764088359277300251919157654524533098335120096099931801 = (646081255289402350774306861651954122690133517513469016831321186339593701471909186994849407905168987801 : Int) * 3310745389225258557496042855272858414849242750176310950303187054764088359277300251919157654524533098335120096099931801 := rfl
  have hBridge19 : (q11EdgeS000G031082F00LogP4 * (q11EdgeS000G031082F00LogY ^ 2)) = q11EdgeS000G031082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F00LogY ^ 2) 4 q11EdgeS000G031082F00LogP4 q11EdgeS000G031082F00LogP5 q11EdgeS000G031082F00LogP4_exact hBridge19
theorem q11EdgeS000G031082F00LogP6_exact : (q11EdgeS000G031082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082F00LogP6 := by
  have hBridge1 : q11EdgeS000G031082F00LogP6 = N3.frac (148711505156826656690916338470261410631761644116947067672239808891041398109399230305714461678938577008336002170873449702161) (1056600810457901075167443931289179464776088568161297410602804265828586682638199309558190106772648547513087362105652271467702722102317078962961) := rfl
  have hBridge2 : q11EdgeS000G031082F00LogP5 = N3.frac (646081255289402350774306861651954122690133517513469016831321186339593701471909186994849407905168987801) (3310745389225258557496042855272858414849242750176310950303187054764088359277300251919157654524533098335120096099931801) := rfl
  have hBridge3 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hInt4 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge8 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge10 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge9.trans hBridge8
  have hInt11 : (3310745389225258557496042855272858414849242750176310950303187054764088359277300251919157654524533098335120096099931801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1056600810457901075167443931289179464776088568161297410602804265828586682638199309558190106772648547513087362105652271467702722102317078962961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (646081255289402350774306861651954122690133517513469016831321186339593701471909186994849407905168987801 : Int) * (230174616488778306361 : Int) * (1056600810457901075167443931289179464776088568161297410602804265828586682638199309558190106772648547513087362105652271467702722102317078962961 : Int) = (148711505156826656690916338470261410631761644116947067672239808891041398109399230305714461678938577008336002170873449702161 : Int) * 3310745389225258557496042855272858414849242750176310950303187054764088359277300251919157654524533098335120096099931801 * 319142877581762422543161 := rfl
  have hBridge15 : (q11EdgeS000G031082F00LogP5 * (q11EdgeS000G031082F00LogY ^ 2)) = N3.frac (148711505156826656690916338470261410631761644116947067672239808891041398109399230305714461678938577008336002170873449702161) (1056600810457901075167443931289179464776088568161297410602804265828586682638199309558190106772648547513087362105652271467702722102317078962961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1056600810457901075167443931289179464776088568161297410602804265828586682638199309558190106772648547513087362105652271467702722102317078962961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1056600810457901075167443931289179464776088568161297410602804265828586682638199309558190106772648547513087362105652271467702722102317078962961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148711505156826656690916338470261410631761644116947067672239808891041398109399230305714461678938577008336002170873449702161 : Int) * 1056600810457901075167443931289179464776088568161297410602804265828586682638199309558190106772648547513087362105652271467702722102317078962961 = (148711505156826656690916338470261410631761644116947067672239808891041398109399230305714461678938577008336002170873449702161 : Int) * 1056600810457901075167443931289179464776088568161297410602804265828586682638199309558190106772648547513087362105652271467702722102317078962961 := rfl
  have hBridge19 : (q11EdgeS000G031082F00LogP5 * (q11EdgeS000G031082F00LogY ^ 2)) = q11EdgeS000G031082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F00LogY ^ 2) 5 q11EdgeS000G031082F00LogP5 q11EdgeS000G031082F00LogP6 q11EdgeS000G031082F00LogP5_exact hBridge19
def q11EdgeS000G031082F00LogPositive : QI := ⟨((2345440620641 : Rat) / 1099511627776), ((2345440620643 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082F00LogPositive_exact : logPos q11EdgeS000G031082F00LogArgument q11EdgeS000G031082F00LogK = q11EdgeS000G031082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082F00LogArgument q11EdgeS000G031082F00LogK q11EdgeS000G031082F00LogDown q11EdgeS000G031082F00LogUp q11EdgeS000G031082F00LogY q11EdgeS000G031082F00LogH0 q11EdgeS000G031082F00LogP6 q11EdgeS000G031082F00LogPositive
    q11EdgeS000G031082F00LogDown_exact q11EdgeS000G031082F00LogUp_exact q11EdgeS000G031082F00LogY_exact q11EdgeS000G031082F00LogH0_exact q11EdgeS000G031082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F00LogDown = N3.frac (290049413675) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G031082F00LogUp = N3.frac (1160197654701) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G031082F00LogY = N3.frac (15171506731) (564927320619) := rfl
  have hBridge7 : q11EdgeS000G031082F00LogH0 = N3.frac (1274943541934024539310750162835590016484342807765597992538231671617625139925041453449551676589410938595068256782337620012) (1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385) := rfl
  have hBridge8 : q11EdgeS000G031082F00LogP6 = N3.frac (148711505156826656690916338470261410631761644116947067672239808891041398109399230305714461678938577008336002170873449702161) (1056600810457901075167443931289179464776088568161297410602804265828586682638199309558190106772648547513087362105652271467702722102317078962961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (290049413675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290049413674 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (564927320619 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564927320618 rfl
  have hInt15 : (0 : Int) * 564927320619 ≤ (15171506731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15171506731 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G031082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15171506731 : Int) * (1274943541934024539310750162835590016484342807765597992538231671617625139925041453449551676589410938595068256782337620012 : Int) * (720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315 : Int) = (19342814528097034056072220196119499981448607864127209014033869580784181468607583246463896430308583178220105741177671603926578300772 : Int) * 564927320619 * 1274636974851724544635976499280050489716958458817879715866727016084174018321760596988875696991945242859021236998473743385 := rfl
  have hBridge21 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogH0) = N3.frac (19342814528097034056072220196119499981448607864127209014033869580784181468607583246463896430308583178220105741177671603926578300772) (720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (19342814528097034056072220196119499981448607864127209014033869580784181468607583246463896430308583178220105741177671603926578300772 : Int) * (720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315 : Int) = (38685629056194068112144440392238999962897215728254418028067739161568362937215166492927792860617166356440211482355343207853156601544 : Int) * 1 * 720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogH0)) = N3.frac (38685629056194068112144440392238999962897215728254418028067739161568362937215166492927792860617166356440211482355343207853156601544) (720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1056600810457901075167443931289179464776088568161297410602804265828586682638199309558190106772648547513087362105652271467702722102317078962961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (596902664815845928892903416882108093502992203590397897586624895542246894558383622127604093686105869340730559310816771715560521392474738190108208872592859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15171506731 : Int) * (148711505156826656690916338470261410631761644116947067672239808891041398109399230305714461678938577008336002170873449702161 : Int) * (596902664815845928892903416882108093502992203590397897586624895542246894558383622127604093686105869340730559310816771715560521392474738190108208872592859 : Int) = (2256177601463936832586463415659445234729326746107888988360098762436588217016401096949366143126058182017531500045037154305525556745691 : Int) * 564927320619 * 1056600810457901075167443931289179464776088568161297410602804265828586682638199309558190106772648547513087362105652271467702722102317078962961 := rfl
  have hBridge31 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogP6) = N3.frac (2256177601463936832586463415659445234729326746107888988360098762436588217016401096949366143126058182017531500045037154305525556745691) (596902664815845928892903416882108093502992203590397897586624895542246894558383622127604093686105869340730559310816771715560521392474738190108208872592859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (564927320619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15171506731 : Int) * (15171506731 : Int) * (319142877581762422543161 : Int) = (230174616488778306361 : Int) * 564927320619 * 564927320619 := rfl
  have hBridge36 : (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) = N3.frac (230174616488778306361) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G031082F00LogY ^ 2) = (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogY) := pow_two q11EdgeS000G031082F00LogY
  have hBridge38 : (q11EdgeS000G031082F00LogY ^ 2) = N3.frac (230174616488778306361) (319142877581762422543161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 319142877581762422543161 - (230174616488778306361 : Int) * 1) * (319142877581762422543161 : Int) = (318912702965273644236800 : Int) * 1 * 319142877581762422543161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G031082F00LogY ^ 2)) = N3.frac (318912702965273644236800) (319142877581762422543161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (596902664815845928892903416882108093502992203590397897586624895542246894558383622127604093686105869340730559310816771715560521392474738190108208872592859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (319142877581762422543161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (596472162205240375947060597431420992324197099688177370938154785685938100121653778257154658449867330395473091599457932796218261953893553456292560057139200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (318912702965273644236800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2256177601463936832586463415659445234729326746107888988360098762436588217016401096949366143126058182017531500045037154305525556745691 : Int) * 319142877581762422543161 * (596472162205240375947060597431420992324197099688177370938154785685938100121653778257154658449867330395473091599457932796218261953893553456292560057139200 : Int) = (2256177601463936832586463415659445234729326746107888988360098762436588217016401096949366143126058182017531500045037154305525556745691 : Int) * 596902664815845928892903416882108093502992203590397897586624895542246894558383622127604093686105869340730559310816771715560521392474738190108208872592859 * (318912702965273644236800 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogP6) / ((1 : Rat) - (q11EdgeS000G031082F00LogY ^ 2))) = N3.frac (2256177601463936832586463415659445234729326746107888988360098762436588217016401096949366143126058182017531500045037154305525556745691) (596472162205240375947060597431420992324197099688177370938154785685938100121653778257154658449867330395473091599457932796218261953893553456292560057139200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596472162205240375947060597431420992324197099688177370938154785685938100121653778257154658449867330395473091599457932796218261953893553456292560057139200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (298236081102620187973530298715710496162098549844088685469077392842969050060826889128577329224933665197736545799728966398109130976946776728146280028569600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2256177601463936832586463415659445234729326746107888988360098762436588217016401096949366143126058182017531500045037154305525556745691 : Int) * (298236081102620187973530298715710496162098549844088685469077392842969050060826889128577329224933665197736545799728966398109130976946776728146280028569600 : Int) = (2256177601463936832586463415659445234729326746107888988360098762436588217016401096949366143126058182017531500045037154305525556745691 : Int) * 1 * 596472162205240375947060597431420992324197099688177370938154785685938100121653778257154658449867330395473091599457932796218261953893553456292560057139200 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogP6) / ((1 : Rat) - (q11EdgeS000G031082F00LogY ^ 2)))) = N3.frac (2256177601463936832586463415659445234729326746107888988360098762436588217016401096949366143126058182017531500045037154305525556745691) (298236081102620187973530298715710496162098549844088685469077392842969050060826889128577329224933665197736545799728966398109130976946776728146280028569600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G031082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G031082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G031082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G031082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1160197654701 : Int) * 274877906944 - (290049413675 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS000G031082F00LogUp - q11EdgeS000G031082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160197654700 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (290049413675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1160197654700 : Int) = (1 : Int) * 1099511627776 * (290049413675 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G031082F00LogUp - q11EdgeS000G031082F00LogDown) / q11EdgeS000G031082F00LogDown) = N3.frac (1) (1160197654700) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (298236081102620187973530298715710496162098549844088685469077392842969050060826889128577329224933665197736545799728966398109130976946776728146280028569600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1093532297376274022569611095290938485927694682761658513386617107090886516889698593471450207158090105725034001265672876793066813582138181336536360104755200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((38685629056194068112144440392238999962897215728254418028067739161568362937215166492927792860617166356440211482355343207853156601544 : Int) * 298236081102620187973530298715710496162098549844088685469077392842969050060826889128577329224933665197736545799728966398109130976946776728146280028569600 - (2256177601463936832586463415659445234729326746107888988360098762436588217016401096949366143126058182017531500045037154305525556745691 : Int) * 720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315) * (1093532297376274022569611095290938485927694682761658513386617107090886516889698593471450207158090105725034001265672876793066813582138181336536360104755200 : Int) = (58749231086775134452115483833048894797938125162383794193844426066889493854103372074013850958098873022072612487198542025281545029188890306511455766130653 : Int) * 720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315 * 298236081102620187973530298715710496162098549844088685469077392842969050060826889128577329224933665197736545799728966398109130976946776728146280028569600 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogP6) / ((1 : Rat) - (q11EdgeS000G031082F00LogY ^ 2))))) = N3.frac (58749231086775134452115483833048894797938125162383794193844426066889493854103372074013850958098873022072612487198542025281545029188890306511455766130653) (1093532297376274022569611095290938485927694682761658513386617107090886516889698593471450207158090105725034001265672876793066813582138181336536360104755200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G031082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1093532297376274022569611095290938485927694682761658513386617107090886516889698593471450207158090105725034001265672876793066813582138181336536360104755200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (20857473323369484378235074907130021780542272238953752773029653684442262971681568021229747908746530642033271813691575561391197463648570658426978304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((58749231086775134452115483833048894797938125162383794193844426066889493854103372074013850958098873022072612487198542025281545029188890306511455766130653 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1093532297376274022569611095290938485927694682761658513386617107090886516889698593471450207158090105725034001265672876793066813582138181336536360104755200) * (20857473323369484378235074907130021780542272238953752773029653684442262971681568021229747908746530642033271813691575561391197463648570658426978304000000000000000000000 : Int) = (44492449139014953408084567671830847674232756640460737695886034310405581097244069132614655340346516287579282190062761668486499157659877270366129855483377222228856181929 : Int) * 1093532297376274022569611095290938485927694682761658513386617107090886516889698593471450207158090105725034001265672876793066813582138181336536360104755200 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogP6) / ((1 : Rat) - (q11EdgeS000G031082F00LogY ^ 2))))) + ((q11EdgeS000G031082F00LogK : Rat) * L2.lo)) = N3.frac (44492449139014953408084567671830847674232756640460737695886034310405581097244069132614655340346516287579282190062761668486499157659877270366129855483377222228856181929) (20857473323369484378235074907130021780542272238953752773029653684442262971681568021229747908746530642033271813691575561391197463648570658426978304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (298236081102620187973530298715710496162098549844088685469077392842969050060826889128577329224933665197736545799728966398109130976946776728146280028569600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3280596892128822067708833285872815457783084048284975540159851321272659550669095780414350621474270317175102003797018630379200440746414544009609080314265600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((38685629056194068112144440392238999962897215728254418028067739161568362937215166492927792860617166356440211482355343207853156601544 : Int) * 298236081102620187973530298715710496162098549844088685469077392842969050060826889128577329224933665197736545799728966398109130976946776728146280028569600 + (2256177601463936832586463415659445234729326746107888988360098762436588217016401096949366143126058182017531500045037154305525556745691 : Int) * 720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315) * (3280596892128822067708833285872815457783084048284975540159851321272659550669095780414350621474270317175102003797018630379200440746414544009609080314265600 : Int) = (176247693260325403405982358731353294710716570631659177745578466615042039306232288995646493648657443199103892610368906080230328088557488314255929546797161 : Int) * 720077250964892431812640072450930305674840153826112441975219114489533345540246829079695426850905744073110110570366761642911025355315 * 298236081102620187973530298715710496162098549844088685469077392842969050060826889128577329224933665197736545799728966398109130976946776728146280028569600 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogP6) / ((1 : Rat) - (q11EdgeS000G031082F00LogY ^ 2))))) = N3.frac (176247693260325403405982358731353294710716570631659177745578466615042039306232288995646493648657443199103892610368906080230328088557488314255929546797161) (3280596892128822067708833285872815457783084048284975540159851321272659550669095780414350621474270317175102003797018630379200440746414544009609080314265600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3280596892128822067708833285872815457783084048284975540159851321272659550669095780414350621474270317175102003797018630379200440746414544009609080314265600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160197654700 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3280596892128822067708833285872815457783084048284975540159851321272659550669095780414350621474270317175102003797018630379200440746414544009609080314265600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((176247693260325403405982358731353294710716570631659177745578466615042039306232288995646493648657443199103892610368906080230328088557488314255929546797161 : Int) * 1160197654700 + (1 : Int) * 3280596892128822067708833285872815457783084048284975540159851321272659550669095780414350621474270317175102003797018630379200440746414544009609080314265600) * (3280596892128822067708833285872815457783084048284975540159851321272659550669095780414350621474270317175102003797018630379200440746414544009609080314265600 : Int) = (176247693263153022371456916389678505326118459754080866130228306349078394724898917981609307438522580237700830154389526658887854166712212962611499562594409 : Int) * 3280596892128822067708833285872815457783084048284975540159851321272659550669095780414350621474270317175102003797018630379200440746414544009609080314265600 * 1160197654700 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogP6) / ((1 : Rat) - (q11EdgeS000G031082F00LogY ^ 2))))) + ((q11EdgeS000G031082F00LogUp - q11EdgeS000G031082F00LogDown) / q11EdgeS000G031082F00LogDown)) = N3.frac (176247693263153022371456916389678505326118459754080866130228306349078394724898917981609307438522580237700830154389526658887854166712212962611499562594409) (3280596892128822067708833285872815457783084048284975540159851321272659550669095780414350621474270317175102003797018630379200440746414544009609080314265600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G031082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3280596892128822067708833285872815457783084048284975540159851321272659550669095780414350621474270317175102003797018630379200440746414544009609080314265600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (62572419970108453134705224721390065341626816716861258319088961053326788915044704063689243726239591926099815441074726684173592390945711975280934912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((176247693263153022371456916389678505326118459754080866130228306349078394724898917981609307438522580237700830154389526658887854166712212962611499562594409 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3280596892128822067708833285872815457783084048284975540159851321272659550669095780414350621474270317175102003797018630379200440746414544009609080314265600) * (62572419970108453134705224721390065341626816716861258319088961053326788915044704063689243726239591926099815441074726684173592390945711975280934912000000000000000000000 : Int) = (133477347417098792777067276005279039893414948237966760701222485108441185578854330271596287897875052412556382271123967522216862224614927639616584405669066558044540256773 : Int) * 3280596892128822067708833285872815457783084048284975540159851321272659550669095780414350621474270317175102003797018630379200440746414544009609080314265600 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogP6) / ((1 : Rat) - (q11EdgeS000G031082F00LogY ^ 2))))) + ((q11EdgeS000G031082F00LogUp - q11EdgeS000G031082F00LogDown) / q11EdgeS000G031082F00LogDown)) + ((q11EdgeS000G031082F00LogK : Rat) * L2.hi)) = N3.frac (133477347417098792777067276005279039893414948237966760701222485108441185578854330271596287897875052412556382271123967522216862224614927639616584405669066558044540256773) (62572419970108453134705224721390065341626816716861258319088961053326788915044704063689243726239591926099815441074726684173592390945711975280934912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (20857473323369484378235074907130021780542272238953752773029653684442262971681568021229747908746530642033271813691575561391197463648570658426978304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345440620641 : Int) * 20857473323369484378235074907130021780542272238953752773029653684442262971681568021229747908746530642033271813691575561391197463648570658426978304000000000000000000000 ≤ (44492449139014953408084567671830847674232756640460737695886034310405581097244069132614655340346516287579282190062761668486499157659877270366129855483377222228856181929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12396801480033716745798187386647127984584326150671499683872496754652692429857905075174749841151846572932587657010194584175915091133074787918156058690951391355185659904 rfl
  have hInt114 : (44492449139014953408084567671830847674232756640460737695886034310405581097244069132614655340346516287579282190062761668486499157659877270366129855483377222228856181929 : Int) * 1099511627776 < ((2345440620641 : Int)+1) * 20857473323369484378235074907130021780542272238953752773029653684442262971681568021229747908746530642033271813691575561391197463648570658426978304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8460671843335767632436887520482893795957946088282253089157156929789570541823662946054998067594684069100684156681380977215282372515495870508822245309048608644814340095 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogP6) / ((1 : Rat) - (q11EdgeS000G031082F00LogY ^ 2))))) + ((q11EdgeS000G031082F00LogK : Rat) * L2.lo))) = N3.frac (2345440620641) 1099511627776 := root129_rdn_cert (2345440620641 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (62572419970108453134705224721390065341626816716861258319088961053326788915044704063689243726239591926099815441074726684173592390945711975280934912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345440620643 : Int)-1) * 62572419970108453134705224721390065341626816716861258319088961053326788915044704063689243726239591926099815441074726684173592390945711975280934912000000000000000000000 < (133477347417098792777067276005279039893414948237966760701222485108441185578854330271596287897875052412556382271123967522216862224614927639616584405669066558044540256773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33917453404159423769427534464976522191765565053903305788337982018044971794627383020734901646820445745259357811390372375044227191796482091207240102038045234042238926847 rfl
  have hInt118 : (133477347417098792777067276005279039893414948237966760701222485108441185578854330271596287897875052412556382271123967522216862224614927639616584405669066558044540256773 : Int) * 1099511627776 ≤ (2345440620643 : Int) * 62572419970108453134705224721390065341626816716861258319088961053326788915044704063689243726239591926099815441074726684173592390945711975280934912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28654966565949029365277690256413543149861251662957952530750979035281817120417321042954342079419146180840457629684354309129365199149229884073694809961954765957761073152 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogP6) / ((1 : Rat) - (q11EdgeS000G031082F00LogY ^ 2))))) + ((q11EdgeS000G031082F00LogUp - q11EdgeS000G031082F00LogDown) / q11EdgeS000G031082F00LogDown)) + ((q11EdgeS000G031082F00LogK : Rat) * L2.hi))) = N3.frac (2345440620643) 1099511627776 := root129_rup_cert (2345440620643 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G031082F00LogPositive.lo = N3.frac (2345440620641) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G031082F00LogPositive.hi = N3.frac (2345440620643) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345440620641 : Int) * 1099511627776 = (2345440620641 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogP6) / ((1 : Rat) - (q11EdgeS000G031082F00LogY ^ 2))))) + ((q11EdgeS000G031082F00LogK : Rat) * L2.lo))) = q11EdgeS000G031082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345440620643 : Int) * 1099511627776 = (2345440620643 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082F00LogY * q11EdgeS000G031082F00LogP6) / ((1 : Rat) - (q11EdgeS000G031082F00LogY ^ 2))))) + ((q11EdgeS000G031082F00LogUp - q11EdgeS000G031082F00LogDown) / q11EdgeS000G031082F00LogDown)) + ((q11EdgeS000G031082F00LogK : Rat) * L2.hi))) = q11EdgeS000G031082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G031082F00LogValue : QI := ⟨((2345440620641 : Rat) / 1099511627776), ((2345440620643 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082F00LogValue_exact : logI q11EdgeS000G031082F00LogArgument = q11EdgeS000G031082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082F00LogArgument q11EdgeS000G031082F00LogK q11EdgeS000G031082F00LogPositive q11EdgeS000G031082F00LogValue q11EdgeS000G031082F00LogK_exact q11EdgeS000G031082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F00LogArgument = N3.frac (211285264847980973414162153884767970386059401) (25029205641900528618149519113985010025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt7 : (0 : Int) * 25029205641900528618149519113985010025000000 < (211285264847980973414162153884767970386059401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211285264847980973414162153884767970386059400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082F00LogPositive.lo = N3.frac (2345440620641) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G031082F00LogPositive.hi = N3.frac (2345440620643) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G031082F00LogValue.lo = N3.frac (2345440620641) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G031082F00LogValue.hi = N3.frac (2345440620643) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2345440620641 : Int) * 1099511627776 = (2345440620641 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G031082F00LogPositive.lo = q11EdgeS000G031082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2345440620643 : Int) * 1099511627776 = (2345440620643 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G031082F00LogPositive.hi = q11EdgeS000G031082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082F00AtanMagnitude : Rat := ((14533021315159096671549 : Rat) / 276688093550000000000)
def q11EdgeS000G031082F00AtanReduced : Rat := ((276688093550000000000 : Rat) / 14533021315159096671549)
def q11EdgeS000G031082F00AtanRatio : Rat := ((276688093550000000000 : Rat) / 14533021315159096671549)
def q11EdgeS000G031082F00AtanDown : Rat := ((10466570217 : Rat) / 549755813888)
def q11EdgeS000G031082F00AtanUp : Rat := ((20933140435 : Rat) / 1099511627776)
def q11EdgeS000G031082F00AtanIndex : Nat := 0
theorem q11EdgeS000G031082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082F00AtanArgument = q11EdgeS000G031082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082F00AtanArgument = N3.frac (14533021315159096671549) (276688093550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (0 : Int) * 276688093550000000000 ≤ (14533021315159096671549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14533021315159096671549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082F00AtanMagnitude = N3.frac (14533021315159096671549) (276688093550000000000) := rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14533021315159096671549 : Int) * 276688093550000000000 = (14533021315159096671549 : Int) * 276688093550000000000 := rfl
  have hBridge11 : q11EdgeS000G031082F00AtanArgument = q11EdgeS000G031082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082F00AtanMagnitude = q11EdgeS000G031082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G031082F00AtanMagnitude = N3.frac (14533021315159096671549) (276688093550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (1 : Int) * 276688093550000000000 < (14533021315159096671549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14256333221609096671548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14533021315159096671549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14533021315159096671549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 276688093550000000000 * (14533021315159096671549 : Int) = (276688093550000000000 : Int) * 1 * (14533021315159096671549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082F00AtanMagnitude) = N3.frac (276688093550000000000) (14533021315159096671549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082F00AtanReduced = N3.frac (276688093550000000000) (14533021315159096671549) := rfl
  have hInt14 : (14533021315159096671549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14533021315159096671549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (276688093550000000000 : Int) * 14533021315159096671549 = (276688093550000000000 : Int) * 14533021315159096671549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082F00AtanMagnitude) = q11EdgeS000G031082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082F00AtanIndex_exact : atIdx q11EdgeS000G031082F00AtanReduced = q11EdgeS000G031082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G031082F00AtanReduced = N3.frac (276688093550000000000) (14533021315159096671549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14533021315159096671549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14533021315159096671548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (276688093550000000000 : Int) * 8 < (1 : Int) * 14533021315159096671549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12319516566759096671548 rfl
  have hBridge13 : q11EdgeS000G031082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082F00AtanIndex]
theorem q11EdgeS000G031082F00AtanRatio_exact : (q11EdgeS000G031082F00AtanReduced - (q11EdgeS000G031082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082F00AtanReduced * ((q11EdgeS000G031082F00AtanIndex : Rat) / 4)) = q11EdgeS000G031082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G031082F00AtanReduced = N3.frac (276688093550000000000) (14533021315159096671549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14533021315159096671549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14533021315159096671549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((276688093550000000000 : Int) * 1 - (0 : Int) * 14533021315159096671549) * (14533021315159096671549 : Int) = (276688093550000000000 : Int) * 14533021315159096671549 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082F00AtanReduced - ((q11EdgeS000G031082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (276688093550000000000) (14533021315159096671549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14533021315159096671549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276688093550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14533021315159096671549 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082F00AtanReduced * ((q11EdgeS000G031082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082F00AtanReduced * ((q11EdgeS000G031082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14533021315159096671549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14533021315159096671549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (276688093550000000000 : Int) * 1 * (14533021315159096671549 : Int) = (276688093550000000000 : Int) * 14533021315159096671549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082F00AtanReduced - ((q11EdgeS000G031082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082F00AtanReduced * ((q11EdgeS000G031082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (276688093550000000000) (14533021315159096671549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082F00AtanRatio = N3.frac (276688093550000000000) (14533021315159096671549) := rfl
  have hInt35 : (14533021315159096671549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14533021315159096671549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (276688093550000000000 : Int) * 14533021315159096671549 = (276688093550000000000 : Int) * 14533021315159096671549 := rfl
  have hBridge38 : ((q11EdgeS000G031082F00AtanReduced - ((q11EdgeS000G031082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082F00AtanReduced * ((q11EdgeS000G031082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082F00AtanDown_exact : rdn q11EdgeS000G031082F00AtanRatio = q11EdgeS000G031082F00AtanDown := by
  have hBridge1 : q11EdgeS000G031082F00AtanRatio = N3.frac (276688093550000000000) (14533021315159096671549) := rfl
  have hInt2 : 0 < (14533021315159096671549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20933140434 : Int) * 14533021315159096671549 ≤ (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4857922766682810687734 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 < ((20933140434 : Int)+1) * 14533021315159096671549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9675098548476285983814 rfl
  have hBridge5 : (rdn q11EdgeS000G031082F00AtanRatio) = N3.frac (20933140434) 1099511627776 := root129_rdn_cert (20933140434 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20933140434 : Int) * 549755813888 = (10466570217 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082F00AtanRatio) = q11EdgeS000G031082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082F00AtanUp_exact : rup q11EdgeS000G031082F00AtanRatio = q11EdgeS000G031082F00AtanUp := by
  have hBridge1 : q11EdgeS000G031082F00AtanRatio = N3.frac (276688093550000000000) (14533021315159096671549) := rfl
  have hInt2 : 0 < (14533021315159096671549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20933140435 : Int)-1) * 14533021315159096671549 < (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4857922766682810687733 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 ≤ (20933140435 : Int) * 14533021315159096671549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9675098548476285983815 rfl
  have hBridge5 : (rup q11EdgeS000G031082F00AtanRatio) = N3.frac (20933140435) 1099511627776 := root129_rup_cert (20933140435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082F00AtanUp = N3.frac (20933140435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20933140435 : Int) * 1099511627776 = (20933140435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082F00AtanRatio) = q11EdgeS000G031082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082F00AtanH0 : Rat := ((970748155781712398402296981788033556620518721623525575571940733823137411862554698937103386630076413178421062962986367213 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G031082F00AtanH1 : Rat := ((3211625816102675548498003390214463807658675949187100162548518763677643810824789653417658302863529 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G031082F00AtanH2 : Rat := ((2125187664938836417970368149694595465067551415890059808776054222519266893 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G031082F00AtanH3 : Rat := ((1004499192230375676175968602519720117502934328295 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G031082F00AtanH4 : Rat := ((3323560062111263707598183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G031082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082F00AtanP1 : Rat := ((109549092107391427089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G031082F00AtanP2 : Rat := ((12001003581553730663901224988212003013921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G031082F00AtanP3 : Rat := ((1314699046736764044566191707074627601295663115876145323505969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G031082F00AtanP4 : Rat := ((144024086964465470922082834675782353304779233408492672090644779393807587719794241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G031082F00AtanP5 : Rat := ((15777707968553180839170766241904979534264485829319474556013331025345195682682386703084426994433594449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G031082F00AtanP6 : Rat := ((1728433583490556089579368699653782036345058456568817122709799603991891458920555780928995688149283659168249075121978628961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G031082F00AtanH6_exact : hsum (-q11EdgeS000G031082F00AtanDown ^ 2) 6 0 = q11EdgeS000G031082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10466570217 : Int) * (10466570217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00AtanDown ^ 2) = (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) := pow_two q11EdgeS000G031082F00AtanDown
  have hBridge8 : (q11EdgeS000G031082F00AtanDown ^ 2) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F00AtanDown ^ 2)) = N3.frac (-109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082F00AtanH5_exact : hsum (-q11EdgeS000G031082F00AtanDown ^ 2) 5 1 = q11EdgeS000G031082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10466570217 : Int) * (10466570217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00AtanDown ^ 2) = (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) := pow_two q11EdgeS000G031082F00AtanDown
  have hBridge8 : (q11EdgeS000G031082F00AtanDown ^ 2) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F00AtanDown ^ 2)) = N3.frac (-109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-109549092107391427089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH6)) = q11EdgeS000G031082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F00AtanDown ^ 2) 5 0 q11EdgeS000G031082F00AtanH6 q11EdgeS000G031082F00AtanH5 q11EdgeS000G031082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8581ea2b00f1fbad : q11EdgeS000G031082F00AtanH4 = N3.frac (3323560062111263707598183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanH4_exact : hsum (-q11EdgeS000G031082F00AtanDown ^ 2) 4 2 = q11EdgeS000G031082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10466570217 : Int) * (10466570217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00AtanDown ^ 2) = (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) := pow_two q11EdgeS000G031082F00AtanDown
  have hBridge8 : (q11EdgeS000G031082F00AtanDown ^ 2) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F00AtanDown ^ 2)) = N3.frac (-109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F00AtanH4 = N3.frac (3323560062111263707598183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8581ea2b00f1fbad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-109549092107391427089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-109549092107391427089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH5) = N3.frac (-109549092107391427089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-109549092107391427089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323560062111263707598183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH5)) = N3.frac (3323560062111263707598183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323560062111263707598183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323560062111263707598183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH5)) = q11EdgeS000G031082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F00AtanDown ^ 2) 4 1 q11EdgeS000G031082F00AtanH5 q11EdgeS000G031082F00AtanH4 q11EdgeS000G031082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dbfeb7c35d1b5adb : q11EdgeS000G031082F00AtanH3 = N3.frac (1004499192230375676175968602519720117502934328295) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanH3_exact : hsum (-q11EdgeS000G031082F00AtanDown ^ 2) 3 3 = q11EdgeS000G031082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10466570217 : Int) * (10466570217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00AtanDown ^ 2) = (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) := pow_two q11EdgeS000G031082F00AtanDown
  have hBridge8 : (q11EdgeS000G031082F00AtanDown ^ 2) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F00AtanDown ^ 2)) = N3.frac (-109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F00AtanH3 = N3.frac (1004499192230375676175968602519720117502934328295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dbfeb7c35d1b5adb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F00AtanH4 = N3.frac (3323560062111263707598183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8581ea2b00f1fbad
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-109549092107391427089 : Int) * (3323560062111263707598183 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-40454776374297155580674281817779787217042143 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH4) = N3.frac (-40454776374297155580674281817779787217042143) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-40454776374297155580674281817779787217042143 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004499192230375676175968602519720117502934328295 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH4)) = N3.frac (1004499192230375676175968602519720117502934328295) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004499192230375676175968602519720117502934328295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004499192230375676175968602519720117502934328295 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH4)) = q11EdgeS000G031082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F00AtanDown ^ 2) 3 2 q11EdgeS000G031082F00AtanH4 q11EdgeS000G031082F00AtanH3 q11EdgeS000G031082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f32db23c2ab515eb : q11EdgeS000G031082F00AtanH2 = N3.frac (2125187664938836417970368149694595465067551415890059808776054222519266893) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanH2_exact : hsum (-q11EdgeS000G031082F00AtanDown ^ 2) 2 4 = q11EdgeS000G031082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10466570217 : Int) * (10466570217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00AtanDown ^ 2) = (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) := pow_two q11EdgeS000G031082F00AtanDown
  have hBridge8 : (q11EdgeS000G031082F00AtanDown ^ 2) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F00AtanDown ^ 2)) = N3.frac (-109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F00AtanH2 = N3.frac (2125187664938836417970368149694595465067551415890059808776054222519266893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f32db23c2ab515eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F00AtanH3 = N3.frac (1004499192230375676175968602519720117502934328295) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dbfeb7c35d1b5adb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-109549092107391427089 : Int) * (1004499192230375676175968602519720117502934328295 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-110041974531445711907331177345674857478029507683850042800647682183255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH3) = N3.frac (-110041974531445711907331177345674857478029507683850042800647682183255) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-110041974531445711907331177345674857478029507683850042800647682183255 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125187664938836417970368149694595465067551415890059808776054222519266893 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH3)) = N3.frac (2125187664938836417970368149694595465067551415890059808776054222519266893) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125187664938836417970368149694595465067551415890059808776054222519266893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125187664938836417970368149694595465067551415890059808776054222519266893 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH3)) = q11EdgeS000G031082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F00AtanDown ^ 2) 2 3 q11EdgeS000G031082F00AtanH3 q11EdgeS000G031082F00AtanH2 q11EdgeS000G031082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_afe40680f683ec38 : q11EdgeS000G031082F00AtanH1 = N3.frac (3211625816102675548498003390214463807658675949187100162548518763677643810824789653417658302863529) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanH1_exact : hsum (-q11EdgeS000G031082F00AtanDown ^ 2) 1 5 = q11EdgeS000G031082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10466570217 : Int) * (10466570217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00AtanDown ^ 2) = (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) := pow_two q11EdgeS000G031082F00AtanDown
  have hBridge8 : (q11EdgeS000G031082F00AtanDown ^ 2) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F00AtanDown ^ 2)) = N3.frac (-109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F00AtanH1 = N3.frac (3211625816102675548498003390214463807658675949187100162548518763677643810824789653417658302863529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_afe40680f683ec38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F00AtanH2 = N3.frac (2125187664938836417970368149694595465067551415890059808776054222519266893) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f32db23c2ab515eb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-109549092107391427089 : Int) * (2125187664938836417970368149694595465067551415890059808776054222519266893 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-232812379251876701294907526529725731015882962778222418216426445413774550000599588437341064477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH2) = N3.frac (-232812379251876701294907526529725731015882962778222418216426445413774550000599588437341064477) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-232812379251876701294907526529725731015882962778222418216426445413774550000599588437341064477 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211625816102675548498003390214463807658675949187100162548518763677643810824789653417658302863529 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH2)) = N3.frac (3211625816102675548498003390214463807658675949187100162548518763677643810824789653417658302863529) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211625816102675548498003390214463807658675949187100162548518763677643810824789653417658302863529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211625816102675548498003390214463807658675949187100162548518763677643810824789653417658302863529 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH2)) = q11EdgeS000G031082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F00AtanDown ^ 2) 1 4 q11EdgeS000G031082F00AtanH2 q11EdgeS000G031082F00AtanH1 q11EdgeS000G031082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3a6dfd619afab423 : q11EdgeS000G031082F00AtanH0 = N3.frac (970748155781712398402296981788033556620518721623525575571940733823137411862554698937103386630076413178421062962986367213) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanH0_exact : hsum (-q11EdgeS000G031082F00AtanDown ^ 2) 0 6 = q11EdgeS000G031082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10466570217 : Int) * (10466570217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F00AtanDown ^ 2) = (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) := pow_two q11EdgeS000G031082F00AtanDown
  have hBridge8 : (q11EdgeS000G031082F00AtanDown ^ 2) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F00AtanDown ^ 2)) = N3.frac (-109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F00AtanH0 = N3.frac (970748155781712398402296981788033556620518721623525575571940733823137411862554698937103386630076413178421062962986367213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a6dfd619afab423
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F00AtanH1 = N3.frac (3211625816102675548498003390214463807658675949187100162548518763677643810824789653417658302863529) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_afe40680f683ec38
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-109549092107391427089 : Int) * (3211625816102675548498003390214463807658675949187100162548518763677643810824789653417658302863529 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-117276897447569388258566279505087536646054000743030326305215657477172587136570528144133890287908211054250718173579027 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH1) = N3.frac (-117276897447569388258566279505087536646054000743030326305215657477172587136570528144133890287908211054250718173579027) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-117276897447569388258566279505087536646054000743030326305215657477172587136570528144133890287908211054250718173579027 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970748155781712398402296981788033556620518721623525575571940733823137411862554698937103386630076413178421062962986367213 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH1)) = N3.frac (970748155781712398402296981788033556620518721623525575571940733823137411862554698937103386630076413178421062962986367213) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970748155781712398402296981788033556620518721623525575571940733823137411862554698937103386630076413178421062962986367213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970748155781712398402296981788033556620518721623525575571940733823137411862554698937103386630076413178421062962986367213 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082F00AtanDown ^ 2)) * q11EdgeS000G031082F00AtanH1)) = q11EdgeS000G031082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F00AtanDown ^ 2) 0 5 q11EdgeS000G031082F00AtanH1 q11EdgeS000G031082F00AtanH0 q11EdgeS000G031082F00AtanH1_exact hBridge33
theorem q11EdgeS000G031082F00AtanP0_exact : (q11EdgeS000G031082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G031082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6ac48a819437a0c9 : q11EdgeS000G031082F00AtanP1 = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanP1_exact : (q11EdgeS000G031082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G031082F00AtanP1 = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6ac48a819437a0c9
  have hBridge2 : q11EdgeS000G031082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10466570217 : Int) * (10466570217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F00AtanDown ^ 2) = (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) := pow_two q11EdgeS000G031082F00AtanDown
  have hBridge10 : (q11EdgeS000G031082F00AtanDown ^ 2) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (109549092107391427089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F00AtanP0 * (q11EdgeS000G031082F00AtanDown ^ 2)) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109549092107391427089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (109549092107391427089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F00AtanP0 * (q11EdgeS000G031082F00AtanDown ^ 2)) = q11EdgeS000G031082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F00AtanDown ^ 2) 0 q11EdgeS000G031082F00AtanP0 q11EdgeS000G031082F00AtanP1 q11EdgeS000G031082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cd9d8ba8f79023b1 : q11EdgeS000G031082F00AtanP2 = N3.frac (12001003581553730663901224988212003013921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanP2_exact : (q11EdgeS000G031082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G031082F00AtanP2 = N3.frac (12001003581553730663901224988212003013921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cd9d8ba8f79023b1
  have hBridge2 : q11EdgeS000G031082F00AtanP1 = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6ac48a819437a0c9
  have hBridge3 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10466570217 : Int) * (10466570217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F00AtanDown ^ 2) = (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) := pow_two q11EdgeS000G031082F00AtanDown
  have hBridge10 : (q11EdgeS000G031082F00AtanDown ^ 2) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109549092107391427089 : Int) * (109549092107391427089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (12001003581553730663901224988212003013921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F00AtanP1 * (q11EdgeS000G031082F00AtanDown ^ 2)) = N3.frac (12001003581553730663901224988212003013921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12001003581553730663901224988212003013921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (12001003581553730663901224988212003013921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F00AtanP1 * (q11EdgeS000G031082F00AtanDown ^ 2)) = q11EdgeS000G031082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F00AtanDown ^ 2) 1 q11EdgeS000G031082F00AtanP1 q11EdgeS000G031082F00AtanP2 q11EdgeS000G031082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1cad567e645ccc38 : q11EdgeS000G031082F00AtanP3 = N3.frac (1314699046736764044566191707074627601295663115876145323505969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanP3_exact : (q11EdgeS000G031082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G031082F00AtanP3 = N3.frac (1314699046736764044566191707074627601295663115876145323505969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1cad567e645ccc38
  have hBridge2 : q11EdgeS000G031082F00AtanP2 = N3.frac (12001003581553730663901224988212003013921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cd9d8ba8f79023b1
  have hBridge3 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10466570217 : Int) * (10466570217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F00AtanDown ^ 2) = (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) := pow_two q11EdgeS000G031082F00AtanDown
  have hBridge10 : (q11EdgeS000G031082F00AtanDown ^ 2) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12001003581553730663901224988212003013921 : Int) * (109549092107391427089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1314699046736764044566191707074627601295663115876145323505969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F00AtanP2 * (q11EdgeS000G031082F00AtanDown ^ 2)) = N3.frac (1314699046736764044566191707074627601295663115876145323505969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1314699046736764044566191707074627601295663115876145323505969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1314699046736764044566191707074627601295663115876145323505969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F00AtanP2 * (q11EdgeS000G031082F00AtanDown ^ 2)) = q11EdgeS000G031082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F00AtanDown ^ 2) 2 q11EdgeS000G031082F00AtanP2 q11EdgeS000G031082F00AtanP3 q11EdgeS000G031082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_841371edfed13277 : q11EdgeS000G031082F00AtanP4 = N3.frac (144024086964465470922082834675782353304779233408492672090644779393807587719794241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanP4_exact : (q11EdgeS000G031082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G031082F00AtanP4 = N3.frac (144024086964465470922082834675782353304779233408492672090644779393807587719794241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_841371edfed13277
  have hBridge2 : q11EdgeS000G031082F00AtanP3 = N3.frac (1314699046736764044566191707074627601295663115876145323505969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1cad567e645ccc38
  have hBridge3 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10466570217 : Int) * (10466570217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F00AtanDown ^ 2) = (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) := pow_two q11EdgeS000G031082F00AtanDown
  have hBridge10 : (q11EdgeS000G031082F00AtanDown ^ 2) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1314699046736764044566191707074627601295663115876145323505969 : Int) * (109549092107391427089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (144024086964465470922082834675782353304779233408492672090644779393807587719794241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F00AtanP3 * (q11EdgeS000G031082F00AtanDown ^ 2)) = N3.frac (144024086964465470922082834675782353304779233408492672090644779393807587719794241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144024086964465470922082834675782353304779233408492672090644779393807587719794241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (144024086964465470922082834675782353304779233408492672090644779393807587719794241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F00AtanP3 * (q11EdgeS000G031082F00AtanDown ^ 2)) = q11EdgeS000G031082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F00AtanDown ^ 2) 3 q11EdgeS000G031082F00AtanP3 q11EdgeS000G031082F00AtanP4 q11EdgeS000G031082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_886d0eb39f227c34 : q11EdgeS000G031082F00AtanP5 = N3.frac (15777707968553180839170766241904979534264485829319474556013331025345195682682386703084426994433594449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanP5_exact : (q11EdgeS000G031082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G031082F00AtanP5 = N3.frac (15777707968553180839170766241904979534264485829319474556013331025345195682682386703084426994433594449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_886d0eb39f227c34
  have hBridge2 : q11EdgeS000G031082F00AtanP4 = N3.frac (144024086964465470922082834675782353304779233408492672090644779393807587719794241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_841371edfed13277
  have hBridge3 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10466570217 : Int) * (10466570217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F00AtanDown ^ 2) = (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) := pow_two q11EdgeS000G031082F00AtanDown
  have hBridge10 : (q11EdgeS000G031082F00AtanDown ^ 2) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144024086964465470922082834675782353304779233408492672090644779393807587719794241 : Int) * (109549092107391427089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (15777707968553180839170766241904979534264485829319474556013331025345195682682386703084426994433594449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F00AtanP4 * (q11EdgeS000G031082F00AtanDown ^ 2)) = N3.frac (15777707968553180839170766241904979534264485829319474556013331025345195682682386703084426994433594449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15777707968553180839170766241904979534264485829319474556013331025345195682682386703084426994433594449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (15777707968553180839170766241904979534264485829319474556013331025345195682682386703084426994433594449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F00AtanP4 * (q11EdgeS000G031082F00AtanDown ^ 2)) = q11EdgeS000G031082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F00AtanDown ^ 2) 4 q11EdgeS000G031082F00AtanP4 q11EdgeS000G031082F00AtanP5 q11EdgeS000G031082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_40fe0156c920458f : q11EdgeS000G031082F00AtanP6 = N3.frac (1728433583490556089579368699653782036345058456568817122709799603991891458920555780928995688149283659168249075121978628961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanP6_exact : (q11EdgeS000G031082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G031082F00AtanP6 = N3.frac (1728433583490556089579368699653782036345058456568817122709799603991891458920555780928995688149283659168249075121978628961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_40fe0156c920458f
  have hBridge2 : q11EdgeS000G031082F00AtanP5 = N3.frac (15777707968553180839170766241904979534264485829319474556013331025345195682682386703084426994433594449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_886d0eb39f227c34
  have hBridge3 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10466570217 : Int) * (10466570217 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (109549092107391427089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F00AtanDown ^ 2) = (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanDown) := pow_two q11EdgeS000G031082F00AtanDown
  have hBridge10 : (q11EdgeS000G031082F00AtanDown ^ 2) = N3.frac (109549092107391427089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15777707968553180839170766241904979534264485829319474556013331025345195682682386703084426994433594449 : Int) * (109549092107391427089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1728433583490556089579368699653782036345058456568817122709799603991891458920555780928995688149283659168249075121978628961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F00AtanP5 * (q11EdgeS000G031082F00AtanDown ^ 2)) = N3.frac (1728433583490556089579368699653782036345058456568817122709799603991891458920555780928995688149283659168249075121978628961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1728433583490556089579368699653782036345058456568817122709799603991891458920555780928995688149283659168249075121978628961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1728433583490556089579368699653782036345058456568817122709799603991891458920555780928995688149283659168249075121978628961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F00AtanP5 * (q11EdgeS000G031082F00AtanDown ^ 2)) = q11EdgeS000G031082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F00AtanDown ^ 2) 5 q11EdgeS000G031082F00AtanP5 q11EdgeS000G031082F00AtanP6 q11EdgeS000G031082F00AtanP5_exact hBridge19
def q11EdgeS000G031082F00AtanSeries : QI := ⟨((39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167 : Rat) / (5005 * 2 ^ 507)), ((39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G031082F00AtanShifted : QI := ⟨((39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167 : Rat) / (5005 * 2 ^ 507)), ((39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G031082F00AtanPositive : QI := ⟨((62067825658194958988874500597521402726837100648738930945584512687575822097831904321063084433494761917311291962956880358198003494457397534091179034843317705431325058952219 : Rat) / (95462799072265625 * 2 ^ 507)), ((62067825658231337267225753113164166089436959095155358445515262494879735546765457426577271715241033673099991996785738728683719937539357902501467440866576643668103736693733 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G031082F00AtanValue : QI := ⟨((426544553597 : Rat) / 274877906944), ((853089107195 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_fe46f990fecad351 : q11EdgeS000G031082F00AtanSeries.lo = N3.frac (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef27e22d683bd548 : q11EdgeS000G031082F00AtanSeries.hi = N3.frac (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanSeries_exact : atser q11EdgeS000G031082F00AtanRatio = q11EdgeS000G031082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082F00AtanRatio q11EdgeS000G031082F00AtanDown q11EdgeS000G031082F00AtanUp q11EdgeS000G031082F00AtanH0 q11EdgeS000G031082F00AtanP6 q11EdgeS000G031082F00AtanSeries
    q11EdgeS000G031082F00AtanDown_exact q11EdgeS000G031082F00AtanUp_exact q11EdgeS000G031082F00AtanH0_exact q11EdgeS000G031082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F00AtanDown = N3.frac (10466570217) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G031082F00AtanUp = N3.frac (20933140435) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G031082F00AtanH0 = N3.frac (970748155781712398402296981788033556620518721623525575571940733823137411862554698937103386630076413178421062962986367213) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3a6dfd619afab423
  have hBridge7 : q11EdgeS000G031082F00AtanP6 = N3.frac (1728433583490556089579368699653782036345058456568817122709799603991891458920555780928995688149283659168249075121978628961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_40fe0156c920458f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (10466570217 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10466570217 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (10466570217 : Int) * (970748155781712398402296981788033556620518721623525575571940733823137411862554698937103386630076413178421062962986367213 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (10160403735512547342377119973971623430720904422835706675819057625522374580499077509428487862752193782607448204693874884448611095221 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanH0) = N3.frac (10160403735512547342377119973971623430720904422835706675819057625522374580499077509428487862752193782607448204693874884448611095221) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10466570217 : Int) * (1728433583490556089579368699653782036345058456568817122709799603991891458920555780928995688149283659168249075121978628961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (18090771467024837267959404489458293273018800376647169307474022869179925453434568105758602861304712196935174761709497159993696254537 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanP6) = N3.frac (18090771467024837267959404489458293273018800376647169307474022869179925453434568105758602861304712196935174761709497159993696254537) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (18090771467024837267959404489458293273018800376647169307474022869179925453434568105758602861304712196935174761709497159993696254537 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (18090771467024837267959404489458293273018800376647169307474022869179925453434568105758602861304712196935174761709497159993696254537 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanP6) / (13 : Rat)) = N3.frac (18090771467024837267959404489458293273018800376647169307474022869179925453434568105758602861304712196935174761709497159993696254537) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((10160403735512547342377119973971623430720904422835706675819057625522374580499077509428487862752193782607448204693874884448611095221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (18090771467024837267959404489458293273018800376647169307474022869179925453434568105758602861304712196935174761709497159993696254537 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanH0) - ((q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanP6) / (13 : Rat))) = N3.frac (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((10160403735512547342377119973971623430720904422835706675819057625522374580499077509428487862752193782607448204693874884448611095221 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (18090771467024837267959404489458293273018800376647169307474022869179925453434568105758602861304712196935174761709497159993696254537 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (39920316844102650290729228055082213567258359396127790966010131113396701903829276841250964688086359678412701958111620037841388426395660480389075713314547657 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanH0) + ((q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanP6) / (13 : Rat))) = N3.frac (39920316844102650290729228055082213567258359396127790966010131113396701903829276841250964688086359678412701958111620037841388426395660480389075713314547657) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((20933140435 : Int) * 549755813888 - (10466570217 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G031082F00AtanUp - q11EdgeS000G031082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((39920316844102650290729228055082213567258359396127790966010131113396701903829276841250964688086359678412701958111620037841388426395660480389075713314547657 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanH0) + ((q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G031082F00AtanUp - q11EdgeS000G031082F00AtanDown)) = N3.frac (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082F00AtanSeries.lo = N3.frac (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe46f990fecad351
  have hBridge52 : q11EdgeS000G031082F00AtanSeries.hi = N3.frac (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef27e22d683bd548
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanH0) - ((q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanP6) / (13 : Rat))) = q11EdgeS000G031082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanH0) + ((q11EdgeS000G031082F00AtanDown * q11EdgeS000G031082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G031082F00AtanUp - q11EdgeS000G031082F00AtanDown)) = q11EdgeS000G031082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_593e77e0fadfc4c7 : q11EdgeS000G031082F00AtanShifted.lo = N3.frac (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56e966f098ed282c : q11EdgeS000G031082F00AtanShifted.hi = N3.frac (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanShifted_exact : atanS q11EdgeS000G031082F00AtanReduced = q11EdgeS000G031082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082F00AtanReduced q11EdgeS000G031082F00AtanRatio q11EdgeS000G031082F00AtanIndex q11EdgeS000G031082F00AtanSeries q11EdgeS000G031082F00AtanShifted
    q11EdgeS000G031082F00AtanIndex_exact q11EdgeS000G031082F00AtanRatio_exact q11EdgeS000G031082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F00AtanSeries.lo = N3.frac (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe46f990fecad351
  have hBridge5 : q11EdgeS000G031082F00AtanSeries.hi = N3.frac (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ef27e22d683bd548
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082F00AtanSeries.lo) = N3.frac (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082F00AtanSeries.hi) = N3.frac (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082F00AtanShifted.lo = N3.frac (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_593e77e0fadfc4c7
  have hBridge17 : q11EdgeS000G031082F00AtanShifted.hi = N3.frac (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56e966f098ed282c
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082F00AtanSeries.lo) = q11EdgeS000G031082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082F00AtanSeries.hi) = q11EdgeS000G031082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c925b7b917f2bd0f : q11EdgeS000G031082F00AtanPositive.lo = N3.frac (62067825658194958988874500597521402726837100648738930945584512687575822097831904321063084433494761917311291962956880358198003494457397534091179034843317705431325058952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e72d5a36126c7cd : q11EdgeS000G031082F00AtanPositive.hi = N3.frac (62067825658231337267225753113164166089436959095155358445515262494879735546765457426577271715241033673099991996785738728683719937539357902501467440866576643668103736693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G031082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F00AtanPositive_exact : atanP q11EdgeS000G031082F00AtanMagnitude = q11EdgeS000G031082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082F00AtanMagnitude q11EdgeS000G031082F00AtanReduced q11EdgeS000G031082F00AtanShifted q11EdgeS000G031082F00AtanPositive
    q11EdgeS000G031082F00AtanReduced_exact q11EdgeS000G031082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F00AtanMagnitude = N3.frac (14533021315159096671549) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (1 : Int) * 276688093550000000000 < (14533021315159096671549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14256333221609096671548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082F00AtanShifted.lo = N3.frac (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_593e77e0fadfc4c7
  have hBridge24 : q11EdgeS000G031082F00AtanShifted.hi = N3.frac (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56e966f098ed282c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (39920316846009919760252121257970994589611239933270336584178854332396955881237111991738382526062694156663773407776528947785558366287227511428484632743012297 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62067825658194958988874500597521402726837100648738930945584512687575822097831904321063084433494761917311291962956880358198003494457397534091179034843317705431325058952219 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082F00AtanShifted.hi) = N3.frac (62067825658194958988874500597521402726837100648738930945584512687575822097831904321063084433494761917311291962956880358198003494457397534091179034843317705431325058952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (39920316844102650290715298161052604442562030654670908080189906637106683583462521843641696145487215060971267833908415409449748341829144167575880567198554167 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (62067825658231337267225753113164166089436959095155358445515262494879735546765457426577271715241033673099991996785738728683719937539357902501467440866576643668103736693733 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082F00AtanShifted.lo) = N3.frac (62067825658231337267225753113164166089436959095155358445515262494879735546765457426577271715241033673099991996785738728683719937539357902501467440866576643668103736693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082F00AtanPositive.lo = N3.frac (62067825658194958988874500597521402726837100648738930945584512687575822097831904321063084433494761917311291962956880358198003494457397534091179034843317705431325058952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c925b7b917f2bd0f
  have hBridge46 : q11EdgeS000G031082F00AtanPositive.hi = N3.frac (62067825658231337267225753113164166089436959095155358445515262494879735546765457426577271715241033673099991996785738728683719937539357902501467440866576643668103736693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e72d5a36126c7cd
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (62067825658194958988874500597521402726837100648738930945584512687575822097831904321063084433494761917311291962956880358198003494457397534091179034843317705431325058952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62067825658194958988874500597521402726837100648738930945584512687575822097831904321063084433494761917311291962956880358198003494457397534091179034843317705431325058952219 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082F00AtanShifted.hi) = q11EdgeS000G031082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (62067825658231337267225753113164166089436959095155358445515262494879735546765457426577271715241033673099991996785738728683719937539357902501467440866576643668103736693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (62067825658231337267225753113164166089436959095155358445515262494879735546765457426577271715241033673099991996785738728683719937539357902501467440866576643668103736693733 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082F00AtanShifted.lo) = q11EdgeS000G031082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082F00AtanValue_exact : atanI q11EdgeS000G031082F00AtanArgument = q11EdgeS000G031082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082F00AtanArgument q11EdgeS000G031082F00AtanMagnitude q11EdgeS000G031082F00AtanPositive q11EdgeS000G031082F00AtanValue
    q11EdgeS000G031082F00AtanMagnitude_exact q11EdgeS000G031082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F00AtanArgument = N3.frac (14533021315159096671549) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (0 : Int) * 276688093550000000000 ≤ (14533021315159096671549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14533021315159096671549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082F00AtanPositive.lo = N3.frac (62067825658194958988874500597521402726837100648738930945584512687575822097831904321063084433494761917311291962956880358198003494457397534091179034843317705431325058952219) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c925b7b917f2bd0f
  have hBridge10 : q11EdgeS000G031082F00AtanPositive.hi = N3.frac (62067825658231337267225753113164166089436959095155358445515262494879735546765457426577271715241033673099991996785738728683719937539357902501467440866576643668103736693733) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e72d5a36126c7cd
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1706178214388 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (62067825658194958988874500597521402726837100648738930945584512687575822097831904321063084433494761917311291962956880358198003494457397534091179034843317705431325058952219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22103030885270082842290605148606307723542904569069423342233933914319316243298609118995367293078400532654569215698838532731112541467367836663834099431091749133473697234944 rfl
  have hInt13 : (62067825658194958988874500597521402726837100648738930945584512687575822097831904321063084433494761917311291962956880358198003494457397534091179034843317705431325058952219 : Int) * 1099511627776 < ((1706178214388 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17895308940218662419955523837287573518752733713268319019494272377968646771851283818482090744253509395422061287373520245103683281316217105308600667621708250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G031082F00AtanPositive.lo) = N3.frac (1706178214388) 1099511627776 := root129_rdn_cert (1706178214388 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1706178214390 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (62067825658231337267225753113164166089436959095155358445515262494879735546765457426577271715241033673099991996785738728683719937539357902501467440866576643668103736693733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22103031105455412542834123889658106247755940682280528885429937793980579535392655796077899282233615506732271449139441845511415570600637626945237429440263023354471207927807 rfl
  have hInt17 : (62067825658231337267225753113164166089436959095155358445515262494879735546765457426577271715241033673099991996785738728683719937539357902501467440866576643668103736693733 : Int) * 1099511627776 ≤ (1706178214390 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17895308720033332719412005096235774994539697600057213476298268498307383479757237141399558755098294421344359053932916932323380252182947315027197337612536976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G031082F00AtanPositive.hi) = N3.frac (1706178214390) 1099511627776 := root129_rup_cert (1706178214390 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082F00AtanValue.lo = N3.frac (426544553597) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G031082F00AtanValue.hi = N3.frac (853089107195) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706178214388 : Int) * 274877906944 = (426544553597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082F00AtanPositive.lo) = q11EdgeS000G031082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706178214390 : Int) * 549755813888 = (853089107195 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082F00AtanPositive.hi) = q11EdgeS000G031082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082F00 : EV := ⟨⟨((307025223225 : Rat) / 1099511627776), ((307025223229 : Rat) / 1099511627776)⟩, ⟨((2345440620641 : Rat) / 2199023255552), ((2345440620643 : Rat) / 2199023255552)⟩, ⟨((426544553597 : Rat) / 274877906944), ((853089107195 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G031082F00AtU_exact : edge q11EdgeS000G031082F00U q11EdgeS000G031082Y = q11EdgeS000G031082F00 := by
  refine q11Edge082_exact q11EdgeS000G031082F00U q11EdgeS000G031082Y q11EdgeS000G031082F00LogArgument q11EdgeS000G031082F00AtanArgument q11EdgeS000G031082F00LogValue q11EdgeS000G031082F00AtanValue q11EdgeS000G031082F00
    q11EdgeS000G031082F00LogArgument_exact q11EdgeS000G031082F00AtanArgument_exact q11EdgeS000G031082F00LogValue_exact q11EdgeS000G031082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F00U = N3.frac (14533021315159096671549) (5002919711718401005000) := rfl
  have hBridge5 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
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
  have hInt17 : 0 < (5002919711718401005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002919711718401004999 rfl
  have hInt18 : (0 : Int) * 5002919711718401005000 ≤ (14533021315159096671549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14533021315159096671549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082F00LogValue.lo = N3.frac (2345440620641) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G031082F00LogValue.hi = N3.frac (2345440620643) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2345440620641 : Int) * (2199023255552 : Int) = (2345440620641 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.lo) = N3.frac (2345440620641) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2345440620643 : Int) * (2199023255552 : Int) = (2345440620643 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.hi) = N3.frac (2345440620643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082F00AtanValue.lo = N3.frac (426544553597) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G031082F00AtanValue.hi = N3.frac (853089107195) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2345440620641 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146417365089 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.lo) - (1 : Rat)) = N3.frac (146417365089) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14533021315159096671549 : Int) * (146417365089 : Int) * (11001536791728271502278928629760000 : Int) = (2127886687747868387477634652152861 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.lo) - (1 : Rat))) = N3.frac (2127886687747868387477634652152861) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2148737654634428027788853248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (426544553597 : Int) * (2148737654634428027788853248 : Int) = (184405936482640195311484375 : Int) * 1000583942343680201 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082F00AtanValue.lo) = N3.frac (184405936482640195311484375) (2148737654634428027788853248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2148737654634428027788853248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2127886687747868387477634652152861 : Int) * 2148737654634428027788853248 + (184405936482640195311484375 : Int) * 11001536791728271502278928629760000) * (11001536791728271502278928629760000 : Int) = (3072045082538986187472434652152861 : Int) * 11001536791728271502278928629760000 * 2148737654634428027788853248 := rfl
  have hBridge57 : ((q11EdgeS000G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F00AtanValue.lo)) = N3.frac (3072045082538986187472434652152861) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2345440620643 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146417365091 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.hi) - (1 : Rat)) = N3.frac (146417365091) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14533021315159096671549 : Int) * (146417365091 : Int) * (11001536791728271502278928629760000 : Int) = (2127886687776934430107952845495959 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.hi) - (1 : Rat))) = N3.frac (2127886687776934430107952845495959) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (330575023789912004275208192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (853089107195 : Int) * (330575023789912004275208192 : Int) = (28370144074285593520703125 : Int) * 1000583942343680201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082F00AtanValue.hi) = N3.frac (28370144074285593520703125) (330575023789912004275208192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (330575023789912004275208192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2127886687776934430107952845495959 : Int) * 330575023789912004275208192 + (28370144074285593520703125 : Int) * 11001536791728271502278928629760000) * (11001536791728271502278928629760000 : Int) = (3072045082569158982476952845495959 : Int) * 11001536791728271502278928629760000 * 330575023789912004275208192 := rfl
  have hBridge77 : ((q11EdgeS000G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F00AtanValue.hi)) = N3.frac (3072045082569158982476952845495959) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11001536791728271502278928629760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (307025223225 : Int) * 11001536791728271502278928629760000 ≤ (3072045082538986187472434652152861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5274086438002764752473162709467136 rfl
  have hInt80 : (3072045082538986187472434652152861 : Int) * 1099511627776 < ((307025223225 : Int)+1) * 11001536791728271502278928629760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5727450353725506749805765920292863 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F00AtanValue.lo))) = N3.frac (307025223225) 1099511627776 := root129_rdn_cert (307025223225 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11001536791728271502278928629760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((307025223229 : Int)-1) * 11001536791728271502278928629760000 < (3072045082569158982476952845495959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5444815012787310282912746054877183 rfl
  have hInt84 : (3072045082569158982476952845495959 : Int) * 1099511627776 ≤ (307025223229 : Int) * 11001536791728271502278928629760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5556721778940961219366182574882816 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F00AtanValue.hi))) = N3.frac (307025223229) 1099511627776 := root129_rup_cert (307025223229 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082F00.g.lo = N3.frac (307025223225) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (307025223225 : Int) * 1099511627776 = (307025223225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F00AtanValue.lo))) = q11EdgeS000G031082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082F00.g.hi = N3.frac (307025223229) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (307025223229 : Int) * 1099511627776 = (307025223229 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F00AtanValue.hi))) = q11EdgeS000G031082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082F00.l.lo = N3.frac (2345440620641) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2345440620641 : Int) * 2199023255552 = (2345440620641 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.lo) = q11EdgeS000G031082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082F00.l.hi = N3.frac (2345440620643) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2345440620643 : Int) * 2199023255552 = (2345440620643 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F00LogValue.hi) = q11EdgeS000G031082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082F00.a.lo = N3.frac (426544553597) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426544553597 : Int) * 274877906944 = (426544553597 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G031082F00AtanValue.lo = q11EdgeS000G031082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082F00.a.hi = N3.frac (853089107195) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (853089107195 : Int) * 549755813888 = (853089107195 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G031082F00AtanValue.hi = q11EdgeS000G031082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082F00_exact : edge (q11EdgeS000G031082X + frequencyEdge 0) q11EdgeS000G031082Y = q11EdgeS000G031082F00 := by
  rw [q11EdgeS000G031082F00U_exact]
  exact q11EdgeS000G031082F00AtU_exact

end Li2Lean.P0.Q11Data
end
