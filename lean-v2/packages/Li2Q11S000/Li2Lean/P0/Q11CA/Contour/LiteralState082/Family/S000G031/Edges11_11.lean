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
def q11EdgeS000G031082F02U : Rat := ((24538860738595898681549 : Rat) / 5002919711718401005000)
def q11EdgeS000G031082F02LogArgument : Rat := ((602232242649315587716935037484995836513039401 : Rat) / 25029205641900528618149519113985010025000000)
def q11EdgeS000G031082F02AtanArgument : Rat := ((24538860738595898681549 : Rat) / 276688093550000000000)
theorem q11EdgeS000G031082F02U_exact : q11EdgeS000G031082X + frequencyEdge 2 = q11EdgeS000G031082F02U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 2 + (5 : Int) * 5002919711718401005000) * (5002919711718401005000 : Int) = (24538860738595898681549 : Int) * 5002919711718401005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G031082X + frequencyEdge 2) = N3.frac (24538860738595898681549) (5002919711718401005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082F02U = N3.frac (24538860738595898681549) (5002919711718401005000) := rfl
  have hInt9 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24538860738595898681549 : Int) * 5002919711718401005000 = (24538860738595898681549 : Int) * 5002919711718401005000 := rfl
  have hBridge12 : (q11EdgeS000G031082X + frequencyEdge 2) = q11EdgeS000G031082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082F02LogArgument_exact : q11EdgeS000G031082F02U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082F02LogArgument := by
  have hBridge1 : q11EdgeS000G031082F02U = N3.frac (24538860738595898681549) (5002919711718401005000) := rfl
  have hInt2 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24538860738595898681549 : Int) * (24538860738595898681549 : Int) * (25029205641900528618149519113985010025000000 : Int) = (602155686348203254165332537484995836513039401 : Int) * 5002919711718401005000 * 5002919711718401005000 := rfl
  have hBridge6 : (q11EdgeS000G031082F02U * q11EdgeS000G031082F02U) = N3.frac (602155686348203254165332537484995836513039401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02U ^ 2) = (q11EdgeS000G031082F02U * q11EdgeS000G031082F02U) := pow_two q11EdgeS000G031082F02U
  have hBridge8 : (q11EdgeS000G031082F02U ^ 2) = N3.frac (602155686348203254165332537484995836513039401) (25029205641900528618149519113985010025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((602155686348203254165332537484995836513039401 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 25029205641900528618149519113985010025000000) * (25029205641900528618149519113985010025000000 : Int) = (602232242649315587716935037484995836513039401 : Int) * 25029205641900528618149519113985010025000000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082F02U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (602232242649315587716935037484995836513039401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082F02LogArgument = N3.frac (602232242649315587716935037484995836513039401) (25029205641900528618149519113985010025000000) := rfl
  have hInt23 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602232242649315587716935037484995836513039401 : Int) * 25029205641900528618149519113985010025000000 = (602232242649315587716935037484995836513039401 : Int) * 25029205641900528618149519113985010025000000 := rfl
  have hBridge26 : ((q11EdgeS000G031082F02U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082F02AtanArgument_exact : q11EdgeS000G031082F02U / q11EdgeS000G031082Y = q11EdgeS000G031082F02AtanArgument := by
  have hBridge1 : q11EdgeS000G031082F02U = N3.frac (24538860738595898681549) (5002919711718401005000) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24538860738595898681549 : Int) * 1000583942343680201 * (276688093550000000000 : Int) = (24538860738595898681549 : Int) * 5002919711718401005000 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082F02U / q11EdgeS000G031082Y) = N3.frac (24538860738595898681549) (276688093550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082F02AtanArgument = N3.frac (24538860738595898681549) (276688093550000000000) := rfl
  have hInt10 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24538860738595898681549 : Int) * 276688093550000000000 = (24538860738595898681549 : Int) * 276688093550000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082F02U / q11EdgeS000G031082Y) = q11EdgeS000G031082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082F02LogK : Int := 5
def q11EdgeS000G031082F02LogDown : Rat := ((103341984711 : Rat) / 137438953472)
def q11EdgeS000G031082F02LogUp : Rat := ((826735877689 : Rat) / 1099511627776)
def q11EdgeS000G031082F02LogY : Rat := ((-34096968761 : Rat) / 240780938183)
theorem q11EdgeS000G031082F02LogK_exact : logRed q11EdgeS000G031082F02LogArgument = q11EdgeS000G031082F02LogK := by
  have hBridge1 : q11EdgeS000G031082F02LogArgument = N3.frac (602232242649315587716935037484995836513039401) (25029205641900528618149519113985010025000000) := rfl
  have hInt2 : (25029205641900528618149519113985010025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7827043686750442446678290292396830619679399 : Int) * 602232242649315587716935037484995836513039401 + (188327913407481338336082284578997945413506867 : Int) * 25029205641900528618149519113985010025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082F02LogArgument.num = (602232242649315587716935037484995836513039401 : Int) ∧ q11EdgeS000G031082F02LogArgument.den = (25029205641900528618149519113985010025000000 : Nat) := N3.canonical hInt2 (-7827043686750442446678290292396830619679399) (188327913407481338336082284578997945413506867) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 602232242649315587716935037484995836513039401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602232242649315587716935037484995836513039401 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602232242649315587716935037484995836513039401 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25029205641900528618149519113985010025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25029205641900528618149519113985010025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25029205641900528618149519113985010025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (400467290270408457890392305823760160400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602232242649315587716935037484995836513039401 : Int) * 1 * (400467290270408457890392305823760160400000000 : Int) = (602232242649315587716935037484995836513039401 : Int) * 25029205641900528618149519113985010025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082F02LogArgument / pow2z (4 : Int)) = N3.frac (602232242649315587716935037484995836513039401) (400467290270408457890392305823760160400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (400467290270408457890392305823760160400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 400467290270408457890392305823760160399999999 rfl
  have hInt41 : (4 : Int) * 400467290270408457890392305823760160400000000 < (602232242649315587716935037484995836513039401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204827566866312931589235889159946867939118202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G031082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS000G031082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602232242649315587716935037484995836513039401 : Int) - (Nat.log2 25029205641900528618149519113985010025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G031082F02LogArgument (4) he hBridge42
theorem q11EdgeS000G031082F02LogDown_exact : rdn (q11EdgeS000G031082F02LogArgument / pow2z q11EdgeS000G031082F02LogK) = q11EdgeS000G031082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G031082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G031082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F02LogArgument = N3.frac (602232242649315587716935037484995836513039401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800934580540816915780784611647520320800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602232242649315587716935037484995836513039401 : Int) * 1 * (800934580540816915780784611647520320800000000 : Int) = (602232242649315587716935037484995836513039401 : Int) * 25029205641900528618149519113985010025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F02LogArgument / pow2z q11EdgeS000G031082F02LogK) = N3.frac (602232242649315587716935037484995836513039401) (800934580540816915780784611647520320800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800934580540816915780784611647520320800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826735877688 : Int) * 800934580540816915780784611647520320800000000 ≤ (602232242649315587716935037484995836513039401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 457594006433210871078409275631405332334002176 rfl
  have hInt18 : (602232242649315587716935037484995836513039401 : Int) * 1099511627776 < ((826735877688 : Int)+1) * 800934580540816915780784611647520320800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 343340574107606044702375336016114988465997823 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082F02LogArgument / pow2z q11EdgeS000G031082F02LogK)) = N3.frac (826735877688) 1099511627776 := root129_rdn_cert (826735877688 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082F02LogDown = N3.frac (103341984711) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826735877688 : Int) * 137438953472 = (103341984711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082F02LogArgument / pow2z q11EdgeS000G031082F02LogK)) = q11EdgeS000G031082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082F02LogUp_exact : rup (q11EdgeS000G031082F02LogArgument / pow2z q11EdgeS000G031082F02LogK) = q11EdgeS000G031082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G031082F02LogK]
  have hBridge8 : pow2z q11EdgeS000G031082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F02LogArgument = N3.frac (602232242649315587716935037484995836513039401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800934580540816915780784611647520320800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602232242649315587716935037484995836513039401 : Int) * 1 * (800934580540816915780784611647520320800000000 : Int) = (602232242649315587716935037484995836513039401 : Int) * 25029205641900528618149519113985010025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F02LogArgument / pow2z q11EdgeS000G031082F02LogK) = N3.frac (602232242649315587716935037484995836513039401) (800934580540816915780784611647520320800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800934580540816915780784611647520320800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826735877689 : Int)-1) * 800934580540816915780784611647520320800000000 < (602232242649315587716935037484995836513039401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 457594006433210871078409275631405332334002175 rfl
  have hInt18 : (602232242649315587716935037484995836513039401 : Int) * 1099511627776 ≤ (826735877689 : Int) * 800934580540816915780784611647520320800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343340574107606044702375336016114988465997824 rfl
  have hBridge19 : (rup (q11EdgeS000G031082F02LogArgument / pow2z q11EdgeS000G031082F02LogK)) = N3.frac (826735877689) 1099511627776 := root129_rup_cert (826735877689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082F02LogUp = N3.frac (826735877689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826735877689 : Int) * 1099511627776 = (826735877689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082F02LogArgument / pow2z q11EdgeS000G031082F02LogK)) = q11EdgeS000G031082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082F02LogY_exact : logCoordinate q11EdgeS000G031082F02LogDown = q11EdgeS000G031082F02LogY := by
  have hBridge1 : q11EdgeS000G031082F02LogDown = N3.frac (103341984711) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((103341984711 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-34096968761 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082F02LogDown - (1 : Rat)) = N3.frac (-34096968761) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((103341984711 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (240780938183 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082F02LogDown + (1 : Rat)) = N3.frac (240780938183) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-34096968761 : Int) * 137438953472 * (240780938183 : Int) = (-34096968761 : Int) * 137438953472 * (240780938183 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082F02LogDown - (1 : Rat)) / (q11EdgeS000G031082F02LogDown + (1 : Rat))) = N3.frac (-34096968761) (240780938183) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082F02LogDown = ((q11EdgeS000G031082F02LogDown - (1 : Rat)) / (q11EdgeS000G031082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082F02LogDown = N3.frac (-34096968761) (240780938183) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt23 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-34096968761 : Int) * 240780938183 = (-34096968761 : Int) * 240780938183 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082F02LogDown = q11EdgeS000G031082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082F02LogH0 : Rat := ((2284824388013255993196928228485027827641941862496234815035707070076351575344683019673178377084428232891910691522749612 : Rat) / 2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785)
def q11EdgeS000G031082F02LogH1 : Rat := ((13207729968046425828678898491189301552706099712512006326508766932542172435590102637052077092387 : Rat) / 39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065)
def q11EdgeS000G031082F02LogH2 : Rat := ((137006033548738321781500970672780970846628392641796219885693848755952992 : Rat) / 675205315885295574516374965161200464036629034680276646336476356996130585)
def q11EdgeS000G031082F02LogH3 : Rat := ((338029387616324096801222409721111012334782175375 : Rat) / 2329279711263558947147133438295346189307930824853)
def q11EdgeS000G031082F02LogH4 : Rat := ((648193491623339829632468 : Rat) / 5739570559036281066807411)
def q11EdgeS000G031082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082F02LogP1 : Rat := ((1162603278688609875121 : Rat) / 57975460192285667341489)
def q11EdgeS000G031082F02LogP2 : Rat := ((1351646383617505480631874053390159214764641 : Rat) / 3361153984507300068033381584841769392940737121)
def q11EdgeS000G031082F02LogP3 : Rat := ((1571428517221314417396183995001993992104475248662584858416396561 : Rat) / 194864449028945331750757565703088157009128148536876377009084085713169)
def q11EdgeS000G031082F02LogP4 : Rat := ((1826947946346280788138811256163116962537231013614041233314846512385707259689023858881 : Rat) / 11297356107569299545765096476792967993905509195056537699013584613344976421636987194827368641)
def q11EdgeS000G031082F02LogP5 : Rat := ((2124015672415608564584685307181605760463061086649826448276896545931572142232060654834981848676434936799601 : Rat) / 654969419292459281381931871884422778155211994498959116924531997883731508469984173994530285427782509163971836846449)
def q11EdgeS000G031082F02LogP6 : Rat := ((2469387584736378862488188904797650011025446684434053000909148926771200032375852087479598184070137554556320532657132772012626721 : Rat) / 37972153495354433246304988976788556671715680584102242302971401255048034475398637660437576253495723627135175414193788430670201139340022561)
theorem q11EdgeS000G031082F02LogH6_exact : hsum (q11EdgeS000G031082F02LogY ^ 2) 6 0 = q11EdgeS000G031082F02LogH6 := by
  have hBridge1 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt2 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge6 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge8 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082F02LogH5_exact : hsum (q11EdgeS000G031082F02LogY ^ 2) 5 1 = q11EdgeS000G031082F02LogH5 := by
  have hBridge1 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt2 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge6 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge8 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1162603278688609875121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57975460192285667341489 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH6)) = q11EdgeS000G031082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F02LogY ^ 2) 5 0 q11EdgeS000G031082F02LogH6 q11EdgeS000G031082F02LogH5 q11EdgeS000G031082F02LogH6_exact hBridge32
theorem q11EdgeS000G031082F02LogH4_exact : hsum (q11EdgeS000G031082F02LogY ^ 2) 4 2 = q11EdgeS000G031082F02LogH4 := by
  have hBridge1 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt2 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge6 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge8 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F02LogH4 = N3.frac (648193491623339829632468) (5739570559036281066807411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637730062115142340756379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1162603278688609875121 : Int) * (1 : Int) * (637730062115142340756379 : Int) = (1162603278688609875121 : Int) * 57975460192285667341489 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH5) = N3.frac (1162603278688609875121) (637730062115142340756379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (637730062115142340756379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5739570559036281066807411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 637730062115142340756379 + (1162603278688609875121 : Int) * 9) * (5739570559036281066807411 : Int) = (648193491623339829632468 : Int) * 9 * 637730062115142340756379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH5)) = N3.frac (648193491623339829632468) (5739570559036281066807411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5739570559036281066807411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5739570559036281066807411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (648193491623339829632468 : Int) * 5739570559036281066807411 = (648193491623339829632468 : Int) * 5739570559036281066807411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH5)) = q11EdgeS000G031082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F02LogY ^ 2) 4 1 q11EdgeS000G031082F02LogH5 q11EdgeS000G031082F02LogH4 q11EdgeS000G031082F02LogH5_exact hBridge32
theorem q11EdgeS000G031082F02LogH3_exact : hsum (q11EdgeS000G031082F02LogY ^ 2) 3 3 = q11EdgeS000G031082F02LogH3 := by
  have hBridge1 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt2 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge6 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge8 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F02LogH3 = N3.frac (338029387616324096801222409721111012334782175375) (2329279711263558947147133438295346189307930824853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F02LogH4 = N3.frac (648193491623339829632468) (5739570559036281066807411) := rfl
  have hInt19 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5739570559036281066807411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (332754244466222706735304776899335169901132974979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1162603278688609875121 : Int) * (648193491623339829632468 : Int) * (332754244466222706735304776899335169901132974979 : Int) = (753591878585912866559661831682263204807028628 : Int) * 57975460192285667341489 * 5739570559036281066807411 := rfl
  have hBridge23 : ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH4) = N3.frac (753591878585912866559661831682263204807028628) (332754244466222706735304776899335169901132974979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (332754244466222706735304776899335169901132974979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2329279711263558947147133438295346189307930824853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 332754244466222706735304776899335169901132974979 + (753591878585912866559661831682263204807028628 : Int) * 7) * (2329279711263558947147133438295346189307930824853 : Int) = (338029387616324096801222409721111012334782175375 : Int) * 7 * 332754244466222706735304776899335169901132974979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH4)) = N3.frac (338029387616324096801222409721111012334782175375) (2329279711263558947147133438295346189307930824853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2329279711263558947147133438295346189307930824853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2329279711263558947147133438295346189307930824853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (338029387616324096801222409721111012334782175375 : Int) * 2329279711263558947147133438295346189307930824853 = (338029387616324096801222409721111012334782175375 : Int) * 2329279711263558947147133438295346189307930824853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH4)) = q11EdgeS000G031082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F02LogY ^ 2) 3 2 q11EdgeS000G031082F02LogH4 q11EdgeS000G031082F02LogH3 q11EdgeS000G031082F02LogH4_exact hBridge32
theorem q11EdgeS000G031082F02LogH2_exact : hsum (q11EdgeS000G031082F02LogY ^ 2) 2 4 = q11EdgeS000G031082F02LogH2 := by
  have hBridge1 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt2 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge6 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge8 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F02LogH2 = N3.frac (137006033548738321781500970672780970846628392641796219885693848755952992) (675205315885295574516374965161200464036629034680276646336476356996130585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F02LogH3 = N3.frac (338029387616324096801222409721111012334782175375) (2329279711263558947147133438295346189307930824853) := rfl
  have hInt19 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2329279711263558947147133438295346189307930824853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (135041063177059114903274993032240092807325806936055329267295271399226117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1162603278688609875121 : Int) * (338029387616324096801222409721111012334782175375 : Int) * (135041063177059114903274993032240092807325806936055329267295271399226117 : Int) = (392994074335841375645195528108175607860517141148178123679715471345375 : Int) * 57975460192285667341489 * 2329279711263558947147133438295346189307930824853 := rfl
  have hBridge23 : ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH3) = N3.frac (392994074335841375645195528108175607860517141148178123679715471345375) (135041063177059114903274993032240092807325806936055329267295271399226117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135041063177059114903274993032240092807325806936055329267295271399226117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (675205315885295574516374965161200464036629034680276646336476356996130585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 135041063177059114903274993032240092807325806936055329267295271399226117 + (392994074335841375645195528108175607860517141148178123679715471345375 : Int) * 5) * (675205315885295574516374965161200464036629034680276646336476356996130585 : Int) = (137006033548738321781500970672780970846628392641796219885693848755952992 : Int) * 5 * 135041063177059114903274993032240092807325806936055329267295271399226117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH3)) = N3.frac (137006033548738321781500970672780970846628392641796219885693848755952992) (675205315885295574516374965161200464036629034680276646336476356996130585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (675205315885295574516374965161200464036629034680276646336476356996130585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (675205315885295574516374965161200464036629034680276646336476356996130585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137006033548738321781500970672780970846628392641796219885693848755952992 : Int) * 675205315885295574516374965161200464036629034680276646336476356996130585 = (137006033548738321781500970672780970846628392641796219885693848755952992 : Int) * 675205315885295574516374965161200464036629034680276646336476356996130585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH3)) = q11EdgeS000G031082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F02LogY ^ 2) 2 3 q11EdgeS000G031082F02LogH3 q11EdgeS000G031082F02LogH2 q11EdgeS000G031082F02LogH3_exact hBridge32
theorem q11EdgeS000G031082F02LogH1_exact : hsum (q11EdgeS000G031082F02LogY ^ 2) 1 5 = q11EdgeS000G031082F02LogH1 := by
  have hBridge1 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt2 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge6 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge8 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F02LogH1 = N3.frac (13207729968046425828678898491189301552706099712512006326508766932542172435590102637052077092387) (39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F02LogH2 = N3.frac (137006033548738321781500970672780970846628392641796219885693848755952992) (675205315885295574516374965161200464036629034680276646336476356996130585) := rfl
  have hInt19 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (675205315885295574516374965161200464036629034680276646336476356996130585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1162603278688609875121 : Int) * (137006033548738321781500970672780970846628392641796219885693848755952992 : Int) * (39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065 : Int) = (159283663803884853320212060493423519745236592221705284148076704128724668599382427026466312032 : Int) * 57975460192285667341489 * 675205315885295574516374965161200464036629034680276646336476356996130585 := rfl
  have hBridge23 : ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH2) = N3.frac (159283663803884853320212060493423519745236592221705284148076704128724668599382427026466312032) (39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065 + (159283663803884853320212060493423519745236592221705284148076704128724668599382427026466312032 : Int) * 3) * (39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065 : Int) = (13207729968046425828678898491189301552706099712512006326508766932542172435590102637052077092387 : Int) * 3 * 39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH2)) = N3.frac (13207729968046425828678898491189301552706099712512006326508766932542172435590102637052077092387) (39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13207729968046425828678898491189301552706099712512006326508766932542172435590102637052077092387 : Int) * 39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065 = (13207729968046425828678898491189301552706099712512006326508766932542172435590102637052077092387 : Int) * 39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH2)) = q11EdgeS000G031082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F02LogY ^ 2) 1 4 q11EdgeS000G031082F02LogH2 q11EdgeS000G031082F02LogH1 q11EdgeS000G031082F02LogH2_exact hBridge32
theorem q11EdgeS000G031082F02LogH0_exact : hsum (q11EdgeS000G031082F02LogY ^ 2) 0 6 = q11EdgeS000G031082F02LogH0 := by
  have hBridge1 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt2 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge6 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge8 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082F02LogH0 = N3.frac (2284824388013255993196928228485027827641941862496234815035707070076351575344683019673178377084428232891910691522749612) (2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082F02LogH1 = N3.frac (13207729968046425828678898491189301552706099712512006326508766932542172435590102637052077092387) (39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065) := rfl
  have hInt19 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1162603278688609875121 : Int) * (13207729968046425828678898491189301552706099712512006326508766932542172435590102637052077092387 : Int) * (2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785 : Int) = (15355350164884583208534292405502901334132301557341474892203697409221898496187856782130938077161838638748276849803827 : Int) * 57975460192285667341489 * 39145338912727622926076059292087634098882589360870903127082070685240343300972160630076832341065 := rfl
  have hBridge23 : ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH1) = N3.frac (15355350164884583208534292405502901334132301557341474892203697409221898496187856782130938077161838638748276849803827) (2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785 + (15355350164884583208534292405502901334132301557341474892203697409221898496187856782130938077161838638748276849803827 : Int) * 1) * (2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785 : Int) = (2284824388013255993196928228485027827641941862496234815035707070076351575344683019673178377084428232891910691522749612 : Int) * 1 * 2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH1)) = N3.frac (2284824388013255993196928228485027827641941862496234815035707070076351575344683019673178377084428232891910691522749612) (2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2284824388013255993196928228485027827641941862496234815035707070076351575344683019673178377084428232891910691522749612 : Int) * 2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785 = (2284824388013255993196928228485027827641941862496234815035707070076351575344683019673178377084428232891910691522749612 : Int) * 2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082F02LogY ^ 2) * q11EdgeS000G031082F02LogH1)) = q11EdgeS000G031082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082F02LogY ^ 2) 0 5 q11EdgeS000G031082F02LogH1 q11EdgeS000G031082F02LogH0 q11EdgeS000G031082F02LogH1_exact hBridge32
theorem q11EdgeS000G031082F02LogP0_exact : (q11EdgeS000G031082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082F02LogP0 := by
  have hBridge1 : q11EdgeS000G031082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082F02LogP1_exact : (q11EdgeS000G031082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082F02LogP1 := by
  have hBridge1 : q11EdgeS000G031082F02LogP1 = N3.frac (1162603278688609875121) (57975460192285667341489) := rfl
  have hBridge2 : q11EdgeS000G031082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt4 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge8 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge10 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1162603278688609875121 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 1 * 57975460192285667341489 := rfl
  have hBridge15 : (q11EdgeS000G031082F02LogP0 * (q11EdgeS000G031082F02LogY ^ 2)) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1162603278688609875121 : Int) * 57975460192285667341489 = (1162603278688609875121 : Int) * 57975460192285667341489 := rfl
  have hBridge19 : (q11EdgeS000G031082F02LogP0 * (q11EdgeS000G031082F02LogY ^ 2)) = q11EdgeS000G031082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F02LogY ^ 2) 0 q11EdgeS000G031082F02LogP0 q11EdgeS000G031082F02LogP1 q11EdgeS000G031082F02LogP0_exact hBridge19
theorem q11EdgeS000G031082F02LogP2_exact : (q11EdgeS000G031082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082F02LogP2 := by
  have hBridge1 : q11EdgeS000G031082F02LogP2 = N3.frac (1351646383617505480631874053390159214764641) (3361153984507300068033381584841769392940737121) := rfl
  have hBridge2 : q11EdgeS000G031082F02LogP1 = N3.frac (1162603278688609875121) (57975460192285667341489) := rfl
  have hBridge3 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt4 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge8 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge10 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge9.trans hBridge8
  have hInt11 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3361153984507300068033381584841769392940737121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1162603278688609875121 : Int) * (1162603278688609875121 : Int) * (3361153984507300068033381584841769392940737121 : Int) = (1351646383617505480631874053390159214764641 : Int) * 57975460192285667341489 * 57975460192285667341489 := rfl
  have hBridge15 : (q11EdgeS000G031082F02LogP1 * (q11EdgeS000G031082F02LogY ^ 2)) = N3.frac (1351646383617505480631874053390159214764641) (3361153984507300068033381584841769392940737121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3361153984507300068033381584841769392940737121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3361153984507300068033381584841769392940737121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1351646383617505480631874053390159214764641 : Int) * 3361153984507300068033381584841769392940737121 = (1351646383617505480631874053390159214764641 : Int) * 3361153984507300068033381584841769392940737121 := rfl
  have hBridge19 : (q11EdgeS000G031082F02LogP1 * (q11EdgeS000G031082F02LogY ^ 2)) = q11EdgeS000G031082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F02LogY ^ 2) 1 q11EdgeS000G031082F02LogP1 q11EdgeS000G031082F02LogP2 q11EdgeS000G031082F02LogP1_exact hBridge19
theorem q11EdgeS000G031082F02LogP3_exact : (q11EdgeS000G031082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082F02LogP3 := by
  have hBridge1 : q11EdgeS000G031082F02LogP3 = N3.frac (1571428517221314417396183995001993992104475248662584858416396561) (194864449028945331750757565703088157009128148536876377009084085713169) := rfl
  have hBridge2 : q11EdgeS000G031082F02LogP2 = N3.frac (1351646383617505480631874053390159214764641) (3361153984507300068033381584841769392940737121) := rfl
  have hBridge3 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt4 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge8 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge10 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge9.trans hBridge8
  have hInt11 : (3361153984507300068033381584841769392940737121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (194864449028945331750757565703088157009128148536876377009084085713169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1351646383617505480631874053390159214764641 : Int) * (1162603278688609875121 : Int) * (194864449028945331750757565703088157009128148536876377009084085713169 : Int) = (1571428517221314417396183995001993992104475248662584858416396561 : Int) * 3361153984507300068033381584841769392940737121 * 57975460192285667341489 := rfl
  have hBridge15 : (q11EdgeS000G031082F02LogP2 * (q11EdgeS000G031082F02LogY ^ 2)) = N3.frac (1571428517221314417396183995001993992104475248662584858416396561) (194864449028945331750757565703088157009128148536876377009084085713169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (194864449028945331750757565703088157009128148536876377009084085713169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (194864449028945331750757565703088157009128148536876377009084085713169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1571428517221314417396183995001993992104475248662584858416396561 : Int) * 194864449028945331750757565703088157009128148536876377009084085713169 = (1571428517221314417396183995001993992104475248662584858416396561 : Int) * 194864449028945331750757565703088157009128148536876377009084085713169 := rfl
  have hBridge19 : (q11EdgeS000G031082F02LogP2 * (q11EdgeS000G031082F02LogY ^ 2)) = q11EdgeS000G031082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F02LogY ^ 2) 2 q11EdgeS000G031082F02LogP2 q11EdgeS000G031082F02LogP3 q11EdgeS000G031082F02LogP2_exact hBridge19
theorem q11EdgeS000G031082F02LogP4_exact : (q11EdgeS000G031082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082F02LogP4 := by
  have hBridge1 : q11EdgeS000G031082F02LogP4 = N3.frac (1826947946346280788138811256163116962537231013614041233314846512385707259689023858881) (11297356107569299545765096476792967993905509195056537699013584613344976421636987194827368641) := rfl
  have hBridge2 : q11EdgeS000G031082F02LogP3 = N3.frac (1571428517221314417396183995001993992104475248662584858416396561) (194864449028945331750757565703088157009128148536876377009084085713169) := rfl
  have hBridge3 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt4 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge8 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge10 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge9.trans hBridge8
  have hInt11 : (194864449028945331750757565703088157009128148536876377009084085713169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11297356107569299545765096476792967993905509195056537699013584613344976421636987194827368641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1571428517221314417396183995001993992104475248662584858416396561 : Int) * (1162603278688609875121 : Int) * (11297356107569299545765096476792967993905509195056537699013584613344976421636987194827368641 : Int) = (1826947946346280788138811256163116962537231013614041233314846512385707259689023858881 : Int) * 194864449028945331750757565703088157009128148536876377009084085713169 * 57975460192285667341489 := rfl
  have hBridge15 : (q11EdgeS000G031082F02LogP3 * (q11EdgeS000G031082F02LogY ^ 2)) = N3.frac (1826947946346280788138811256163116962537231013614041233314846512385707259689023858881) (11297356107569299545765096476792967993905509195056537699013584613344976421636987194827368641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11297356107569299545765096476792967993905509195056537699013584613344976421636987194827368641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11297356107569299545765096476792967993905509195056537699013584613344976421636987194827368641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1826947946346280788138811256163116962537231013614041233314846512385707259689023858881 : Int) * 11297356107569299545765096476792967993905509195056537699013584613344976421636987194827368641 = (1826947946346280788138811256163116962537231013614041233314846512385707259689023858881 : Int) * 11297356107569299545765096476792967993905509195056537699013584613344976421636987194827368641 := rfl
  have hBridge19 : (q11EdgeS000G031082F02LogP3 * (q11EdgeS000G031082F02LogY ^ 2)) = q11EdgeS000G031082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F02LogY ^ 2) 3 q11EdgeS000G031082F02LogP3 q11EdgeS000G031082F02LogP4 q11EdgeS000G031082F02LogP3_exact hBridge19
theorem q11EdgeS000G031082F02LogP5_exact : (q11EdgeS000G031082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082F02LogP5 := by
  have hBridge1 : q11EdgeS000G031082F02LogP5 = N3.frac (2124015672415608564584685307181605760463061086649826448276896545931572142232060654834981848676434936799601) (654969419292459281381931871884422778155211994498959116924531997883731508469984173994530285427782509163971836846449) := rfl
  have hBridge2 : q11EdgeS000G031082F02LogP4 = N3.frac (1826947946346280788138811256163116962537231013614041233314846512385707259689023858881) (11297356107569299545765096476792967993905509195056537699013584613344976421636987194827368641) := rfl
  have hBridge3 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt4 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge8 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge10 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge9.trans hBridge8
  have hInt11 : (11297356107569299545765096476792967993905509195056537699013584613344976421636987194827368641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (654969419292459281381931871884422778155211994498959116924531997883731508469984173994530285427782509163971836846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1826947946346280788138811256163116962537231013614041233314846512385707259689023858881 : Int) * (1162603278688609875121 : Int) * (654969419292459281381931871884422778155211994498959116924531997883731508469984173994530285427782509163971836846449 : Int) = (2124015672415608564584685307181605760463061086649826448276896545931572142232060654834981848676434936799601 : Int) * 11297356107569299545765096476792967993905509195056537699013584613344976421636987194827368641 * 57975460192285667341489 := rfl
  have hBridge15 : (q11EdgeS000G031082F02LogP4 * (q11EdgeS000G031082F02LogY ^ 2)) = N3.frac (2124015672415608564584685307181605760463061086649826448276896545931572142232060654834981848676434936799601) (654969419292459281381931871884422778155211994498959116924531997883731508469984173994530285427782509163971836846449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (654969419292459281381931871884422778155211994498959116924531997883731508469984173994530285427782509163971836846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (654969419292459281381931871884422778155211994498959116924531997883731508469984173994530285427782509163971836846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2124015672415608564584685307181605760463061086649826448276896545931572142232060654834981848676434936799601 : Int) * 654969419292459281381931871884422778155211994498959116924531997883731508469984173994530285427782509163971836846449 = (2124015672415608564584685307181605760463061086649826448276896545931572142232060654834981848676434936799601 : Int) * 654969419292459281381931871884422778155211994498959116924531997883731508469984173994530285427782509163971836846449 := rfl
  have hBridge19 : (q11EdgeS000G031082F02LogP4 * (q11EdgeS000G031082F02LogY ^ 2)) = q11EdgeS000G031082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F02LogY ^ 2) 4 q11EdgeS000G031082F02LogP4 q11EdgeS000G031082F02LogP5 q11EdgeS000G031082F02LogP4_exact hBridge19
theorem q11EdgeS000G031082F02LogP6_exact : (q11EdgeS000G031082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082F02LogP6 := by
  have hBridge1 : q11EdgeS000G031082F02LogP6 = N3.frac (2469387584736378862488188904797650011025446684434053000909148926771200032375852087479598184070137554556320532657132772012626721) (37972153495354433246304988976788556671715680584102242302971401255048034475398637660437576253495723627135175414193788430670201139340022561) := rfl
  have hBridge2 : q11EdgeS000G031082F02LogP5 = N3.frac (2124015672415608564584685307181605760463061086649826448276896545931572142232060654834981848676434936799601) (654969419292459281381931871884422778155211994498959116924531997883731508469984173994530285427782509163971836846449) := rfl
  have hBridge3 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hInt4 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge8 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge10 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge9.trans hBridge8
  have hInt11 : (654969419292459281381931871884422778155211994498959116924531997883731508469984173994530285427782509163971836846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37972153495354433246304988976788556671715680584102242302971401255048034475398637660437576253495723627135175414193788430670201139340022561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2124015672415608564584685307181605760463061086649826448276896545931572142232060654834981848676434936799601 : Int) * (1162603278688609875121 : Int) * (37972153495354433246304988976788556671715680584102242302971401255048034475398637660437576253495723627135175414193788430670201139340022561 : Int) = (2469387584736378862488188904797650011025446684434053000909148926771200032375852087479598184070137554556320532657132772012626721 : Int) * 654969419292459281381931871884422778155211994498959116924531997883731508469984173994530285427782509163971836846449 * 57975460192285667341489 := rfl
  have hBridge15 : (q11EdgeS000G031082F02LogP5 * (q11EdgeS000G031082F02LogY ^ 2)) = N3.frac (2469387584736378862488188904797650011025446684434053000909148926771200032375852087479598184070137554556320532657132772012626721) (37972153495354433246304988976788556671715680584102242302971401255048034475398637660437576253495723627135175414193788430670201139340022561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37972153495354433246304988976788556671715680584102242302971401255048034475398637660437576253495723627135175414193788430670201139340022561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37972153495354433246304988976788556671715680584102242302971401255048034475398637660437576253495723627135175414193788430670201139340022561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2469387584736378862488188904797650011025446684434053000909148926771200032375852087479598184070137554556320532657132772012626721 : Int) * 37972153495354433246304988976788556671715680584102242302971401255048034475398637660437576253495723627135175414193788430670201139340022561 = (2469387584736378862488188904797650011025446684434053000909148926771200032375852087479598184070137554556320532657132772012626721 : Int) * 37972153495354433246304988976788556671715680584102242302971401255048034475398637660437576253495723627135175414193788430670201139340022561 := rfl
  have hBridge19 : (q11EdgeS000G031082F02LogP5 * (q11EdgeS000G031082F02LogY ^ 2)) = q11EdgeS000G031082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F02LogY ^ 2) 5 q11EdgeS000G031082F02LogP5 q11EdgeS000G031082F02LogP6 q11EdgeS000G031082F02LogP5_exact hBridge19
def q11EdgeS000G031082F02LogPositive : QI := ⟨((3497106449467 : Rat) / 1099511627776), ((3497106449511 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082F02LogPositive_exact : logPos q11EdgeS000G031082F02LogArgument q11EdgeS000G031082F02LogK = q11EdgeS000G031082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082F02LogArgument q11EdgeS000G031082F02LogK q11EdgeS000G031082F02LogDown q11EdgeS000G031082F02LogUp q11EdgeS000G031082F02LogY q11EdgeS000G031082F02LogH0 q11EdgeS000G031082F02LogP6 q11EdgeS000G031082F02LogPositive
    q11EdgeS000G031082F02LogDown_exact q11EdgeS000G031082F02LogUp_exact q11EdgeS000G031082F02LogY_exact q11EdgeS000G031082F02LogH0_exact q11EdgeS000G031082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F02LogDown = N3.frac (103341984711) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G031082F02LogUp = N3.frac (826735877689) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G031082F02LogY = N3.frac (-34096968761) (240780938183) := rfl
  have hBridge7 : q11EdgeS000G031082F02LogH0 = N3.frac (2284824388013255993196928228485027827641941862496234815035707070076351575344683019673178377084428232891910691522749612) (2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785) := rfl
  have hBridge8 : q11EdgeS000G031082F02LogP6 = N3.frac (2469387584736378862488188904797650011025446684434053000909148926771200032375852087479598184070137554556320532657132772012626721) (37972153495354433246304988976788556671715680584102242302971401255048034475398637660437576253495723627135175414193788430670201139340022561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (103341984711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103341984710 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (240780938183 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240780938182 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-34096968761 : Int) * 1 < (0 : Int) * 240780938183 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34096968760 rfl
  have hBridge16 : q11EdgeS000G031082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G031082F02LogY) = N3.frac (34096968761) (240780938183) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34096968761) (240780938183))
  have hInt18 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-34096968761 : Int) * (2284824388013255993196928228485027827641941862496234815035707070076351575344683019673178377084428232891910691522749612 : Int) * (546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655 : Int) = (-77905585782458932453931690327813064195322983978912275968393117067940197549380794729243511553028427716461911538453101041188870732 : Int) * 240780938183 * 2269469037848371409988393936079524926307809560938893340143503372667129676848495162891047439007266394253162414672945785 := rfl
  have hBridge22 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogH0) = N3.frac (-77905585782458932453931690327813064195322983978912275968393117067940197549380794729243511553028427716461911538453101041188870732) (546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-77905585782458932453931690327813064195322983978912275968393117067940197549380794729243511553028427716461911538453101041188870732 : Int) * (546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655 : Int) = (-155811171564917864907863380655626128390645967957824551936786234135880395098761589458487023106056855432923823076906202082377741464 : Int) * 1 * 546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogH0)) = N3.frac (-155811171564917864907863380655626128390645967957824551936786234135880395098761589458487023106056855432923823076906202082377741464) (546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (37972153495354433246304988976788556671715680584102242302971401255048034475398637660437576253495723627135175414193788430670201139340022561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9142970743440323169153561563984621885834165511272495336503444522808609405716612208800235792623302568320087212789855992907782281791606141677966346663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34096968761 : Int) * (2469387584736378862488188904797650011025446684434053000909148926771200032375852087479598184070137554556320532657132772012626721 : Int) * (9142970743440323169153561563984621885834165511272495336503444522808609405716612208800235792623302568320087212789855992907782281791606141677966346663 : Int) = (84198631335557550494520491818352275452145961175218930136617555555214284098401617237548498507071808030679794417113136451143868403490862681 : Int) * 240780938183 * 37972153495354433246304988976788556671715680584102242302971401255048034475398637660437576253495723627135175414193788430670201139340022561 := rfl
  have hBridge32 : ((-q11EdgeS000G031082F02LogY) * q11EdgeS000G031082F02LogP6) = N3.frac (84198631335557550494520491818352275452145961175218930136617555555214284098401617237548498507071808030679794417113136451143868403490862681) (9142970743440323169153561563984621885834165511272495336503444522808609405716612208800235792623302568320087212789855992907782281791606141677966346663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (240780938183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-34096968761 : Int) * (-34096968761 : Int) * (57975460192285667341489 : Int) = (1162603278688609875121 : Int) * 240780938183 * 240780938183 := rfl
  have hBridge37 : (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) = N3.frac (1162603278688609875121) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G031082F02LogY ^ 2) = (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogY) := pow_two q11EdgeS000G031082F02LogY
  have hBridge39 : (q11EdgeS000G031082F02LogY ^ 2) = N3.frac (1162603278688609875121) (57975460192285667341489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57975460192285667341489 - (1162603278688609875121 : Int) * 1) * (57975460192285667341489 : Int) = (56812856913597057466368 : Int) * 1 * 57975460192285667341489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G031082F02LogY ^ 2)) = N3.frac (56812856913597057466368) (57975460192285667341489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9142970743440323169153561563984621885834165511272495336503444522808609405716612208800235792623302568320087212789855992907782281791606141677966346663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57975460192285667341489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8959623380124487701091301872778723653546642430023457823742168026684137209320192886556483258848682001997393319408716303282760958541030364769687699456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56812856913597057466368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (84198631335557550494520491818352275452145961175218930136617555555214284098401617237548498507071808030679794417113136451143868403490862681 : Int) * 57975460192285667341489 * (8959623380124487701091301872778723653546642430023457823742168026684137209320192886556483258848682001997393319408716303282760958541030364769687699456 : Int) = (84198631335557550494520491818352275452145961175218930136617555555214284098401617237548498507071808030679794417113136451143868403490862681 : Int) * 9142970743440323169153561563984621885834165511272495336503444522808609405716612208800235792623302568320087212789855992907782281791606141677966346663 * (56812856913597057466368 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G031082F02LogY) * q11EdgeS000G031082F02LogP6) / ((1 : Rat) - (q11EdgeS000G031082F02LogY ^ 2))) = N3.frac (84198631335557550494520491818352275452145961175218930136617555555214284098401617237548498507071808030679794417113136451143868403490862681) (8959623380124487701091301872778723653546642430023457823742168026684137209320192886556483258848682001997393319408716303282760958541030364769687699456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8959623380124487701091301872778723653546642430023457823742168026684137209320192886556483258848682001997393319408716303282760958541030364769687699456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4479811690062243850545650936389361826773321215011728911871084013342068604660096443278241629424341000998696659704358151641380479270515182384843849728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (84198631335557550494520491818352275452145961175218930136617555555214284098401617237548498507071808030679794417113136451143868403490862681 : Int) * (4479811690062243850545650936389361826773321215011728911871084013342068604660096443278241629424341000998696659704358151641380479270515182384843849728 : Int) = (84198631335557550494520491818352275452145961175218930136617555555214284098401617237548498507071808030679794417113136451143868403490862681 : Int) * 1 * 8959623380124487701091301872778723653546642430023457823742168026684137209320192886556483258848682001997393319408716303282760958541030364769687699456 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G031082F02LogY) * q11EdgeS000G031082F02LogP6) / ((1 : Rat) - (q11EdgeS000G031082F02LogY ^ 2)))) = N3.frac (84198631335557550494520491818352275452145961175218930136617555555214284098401617237548498507071808030679794417113136451143868403490862681) (4479811690062243850545650936389361826773321215011728911871084013342068604660096443278241629424341000998696659704358151641380479270515182384843849728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS000G031082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G031082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G031082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G031082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((826735877689 : Int) * 137438953472 - (103341984711 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G031082F02LogUp - q11EdgeS000G031082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826735877688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (103341984711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (826735877688 : Int) = (1 : Int) * 1099511627776 * (103341984711 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G031082F02LogUp - q11EdgeS000G031082F02LogDown) / q11EdgeS000G031082F02LogDown) = N3.frac (1) (826735877688) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4479811690062243850545650936389361826773321215011728911871084013342068604660096443278241629424341000998696659704358151641380479270515182384843849728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (739168928860270235340032404504244701417598000476935270458728862201441319768915913140909868855016265164784948851219095020827779079635005093499235205120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-155811171564917864907863380655626128390645967957824551936786234135880395098761589458487023106056855432923823076906202082377741464 : Int) * 4479811690062243850545650936389361826773321215011728911871084013342068604660096443278241629424341000998696659704358151641380479270515182384843849728 - (84198631335557550494520491818352275452145961175218930136617555555214284098401617237548498507071808030679794417113136451143868403490862681 : Int) * 546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655) * (739168928860270235340032404504244701417598000476935270458728862201441319768915913140909868855016265164784948851219095020827779079635005093499235205120 : Int) = (-210763757053359468764040467255320842304706021263171922711119384879454551482739820398717738199631068693755819981179742440848314458191809728757277558621 : Int) * 546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655 * 4479811690062243850545650936389361826773321215011728911871084013342068604660096443278241629424341000998696659704358151641380479270515182384843849728 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082F02LogY) * q11EdgeS000G031082F02LogP6) / ((1 : Rat) - (q11EdgeS000G031082F02LogY ^ 2))))) = N3.frac (-210763757053359468764040467255320842304706021263171922711119384879454551482739820398717738199631068693755819981179742440848314458191809728757277558621) (739168928860270235340032404504244701417598000476935270458728862201441319768915913140909868855016265164784948851219095020827779079635005093499235205120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G031082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (739168928860270235340032404504244701417598000476935270458728862201441319768915913140909868855016265164784948851219095020827779079635005093499235205120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14098528458791165072250984277806180981018028268374162110495164150265528102281873953645894410229039481445025422119504833618693906395626165266022400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-210763757053359468764040467255320842304706021263171922711119384879454551482739820398717738199631068693755819981179742440848314458191809728757277558621 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 739168928860270235340032404504244701417598000476935270458728862201441319768915913140909868855016265164784948851219095020827779079635005093499235205120) * (14098528458791165072250984277806180981018028268374162110495164150265528102281873953645894410229039481445025422119504833618693906395626165266022400000000000000000000 : Int) = (44841776617654724931065386478937358599047151181864895260311066993001961203637005648839715052932740416649125358266261431162791090218522270232040225349926932695749079 : Int) * 739168928860270235340032404504244701417598000476935270458728862201441319768915913140909868855016265164784948851219095020827779079635005093499235205120 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082F02LogY) * q11EdgeS000G031082F02LogP6) / ((1 : Rat) - (q11EdgeS000G031082F02LogY ^ 2))))) + ((q11EdgeS000G031082F02LogK : Rat) * L2.lo)) = N3.frac (44841776617654724931065386478937358599047151181864895260311066993001961203637005648839715052932740416649125358266261431162791090218522270232040225349926932695749079) (14098528458791165072250984277806180981018028268374162110495164150265528102281873953645894410229039481445025422119504833618693906395626165266022400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4479811690062243850545650936389361826773321215011728911871084013342068604660096443278241629424341000998696659704358151641380479270515182384843849728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (739168928860270235340032404504244701417598000476935270458728862201441319768915913140909868855016265164784948851219095020827779079635005093499235205120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-155811171564917864907863380655626128390645967957824551936786234135880395098761589458487023106056855432923823076906202082377741464 : Int) * 4479811690062243850545650936389361826773321215011728911871084013342068604660096443278241629424341000998696659704358151641380479270515182384843849728 + (84198631335557550494520491818352275452145961175218930136617555555214284098401617237548498507071808030679794417113136451143868403490862681 : Int) * 546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655) * (739168928860270235340032404504244701417598000476935270458728862201441319768915913140909868855016265164784948851219095020827779079635005093499235205120 : Int) = (-210763757025573920423306475592129080004649770363963755523297137934370758149519106646245204511240064186422123331055410283200979429314333155605292873891 : Int) * 546444884110401203795640029070616144653328324322564048773523277923216162557302280072643808975729072562484005819625571220595408655 * 4479811690062243850545650936389361826773321215011728911871084013342068604660096443278241629424341000998696659704358151641380479270515182384843849728 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F02LogY) * q11EdgeS000G031082F02LogP6) / ((1 : Rat) - (q11EdgeS000G031082F02LogY ^ 2))))) = N3.frac (-210763757025573920423306475592129080004649770363963755523297137934370758149519106646245204511240064186422123331055410283200979429314333155605292873891) (739168928860270235340032404504244701417598000476935270458728862201441319768915913140909868855016265164784948851219095020827779079635005093499235205120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (739168928860270235340032404504244701417598000476935270458728862201441319768915913140909868855016265164784948851219095020827779079635005093499235205120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826735877688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (105595561265752890762861772072034957345371142925276467208389837457348759966987987591558552693573752166397849835888442145832539868519286441928462172160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-210763757025573920423306475592129080004649770363963755523297137934370758149519106646245204511240064186422123331055410283200979429314333155605292873891 : Int) * 826735877688 + (1 : Int) * 739168928860270235340032404504244701417598000476935270458728862201441319768915913140909868855016265164784948851219095020827779079635005093499235205120) * (105595561265752890762861772072034957345371142925276467208389837457348759966987987591558552693573752166397849835888442145832539868519286441928462172160 : Int) = (-30109108146382834188019527358127756735780074100111521515000766973244931088604774026071914493774526847649003870454866518197779891079855698048593929093 : Int) * 739168928860270235340032404504244701417598000476935270458728862201441319768915913140909868855016265164784948851219095020827779079635005093499235205120 * 826735877688 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F02LogY) * q11EdgeS000G031082F02LogP6) / ((1 : Rat) - (q11EdgeS000G031082F02LogY ^ 2))))) + ((q11EdgeS000G031082F02LogUp - q11EdgeS000G031082F02LogDown) / q11EdgeS000G031082F02LogDown)) = N3.frac (-30109108146382834188019527358127756735780074100111521515000766973244931088604774026071914493774526847649003870454866518197779891079855698048593929093) (105595561265752890762861772072034957345371142925276467208389837457348759966987987591558552693573752166397849835888442145832539868519286441928462172160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G031082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (105595561265752890762861772072034957345371142925276467208389837457348759966987987591558552693573752166397849835888442145832539868519286441928462172160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2014075494113023581750140611115168711574004038339166015785023450037932586040267707663699201461291354492146488874214976231241986627946595038003200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-30109108146382834188019527358127756735780074100111521515000766973244931088604774026071914493774526847649003870454866518197779891079855698048593929093 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 105595561265752890762861772072034957345371142925276467208389837457348759966987987591558552693573752166397849835888442145832539868519286441928462172160) * (2014075494113023581750140611115168711574004038339166015785023450037932586040267707663699201461291354492146488874214976231241986627946595038003200000000000000000000 : Int) = (6405968088314535064472308989987070581841247952239637964076992784859319233943513838329612720787195535611645850633187772100817875114816327010734693029116015282730063 : Int) * 105595561265752890762861772072034957345371142925276467208389837457348759966987987591558552693573752166397849835888442145832539868519286441928462172160 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F02LogY) * q11EdgeS000G031082F02LogP6) / ((1 : Rat) - (q11EdgeS000G031082F02LogY ^ 2))))) + ((q11EdgeS000G031082F02LogUp - q11EdgeS000G031082F02LogDown) / q11EdgeS000G031082F02LogDown)) + ((q11EdgeS000G031082F02LogK : Rat) * L2.hi)) = N3.frac (6405968088314535064472308989987070581841247952239637964076992784859319233943513838329612720787195535611645850633187772100817875114816327010734693029116015282730063) (2014075494113023581750140611115168711574004038339166015785023450037932586040267707663699201461291354492146488874214976231241986627946595038003200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14098528458791165072250984277806180981018028268374162110495164150265528102281873953645894410229039481445025422119504833618693906395626165266022400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3497106449467 : Int) * 14098528458791165072250984277806180981018028268374162110495164150265528102281873953645894410229039481445025422119504833618693906395626165266022400000000000000000000 ≤ (44841776617654724931065386478937358599047151181864895260311066993001961203637005648839715052932740416649125358266261431162791090218522270232040225349926932695749079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12695279845290324092143553461384357816828936061545678774546916716649649520442602828429190940368593616121808935352579736520430656433342606317960170965865606942818304 rfl
  have hInt115 : (44841776617654724931065386478937358599047151181864895260311066993001961203637005648839715052932740416649125358266261431162791090218522270232040225349926932695749079 : Int) * 1099511627776 < ((3497106449467 : Int)+1) * 14098528458791165072250984277806180981018028268374162110495164150265528102281873953645894410229039481445025422119504833618693906395626165266022400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1403248613500840980107430816421823164189092206828483335948247433615878581839271125216703469860445865323216486766925097098263249962283558948062229034134393057181695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082F02LogY) * q11EdgeS000G031082F02LogP6) / ((1 : Rat) - (q11EdgeS000G031082F02LogY ^ 2))))) + ((q11EdgeS000G031082F02LogK : Rat) * L2.lo))) = N3.frac (3497106449467) 1099511627776 := root129_rdn_cert (3497106449467 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2014075494113023581750140611115168711574004038339166015785023450037932586040267707663699201461291354492146488874214976231241986627946595038003200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3497106449511 : Int)-1) * 2014075494113023581750140611115168711574004038339166015785023450037932586040267707663699201461291354492146488874214976231241986627946595038003200000000000000000000 < (6405968088314535064472308989987070581841247952239637964076992784859319233943513838329612720787195535611645850633187772100817875114816327010734693029116015282730063 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1130568393440099577693165996867457055548260074804977477432157288445058981268451921486743050671708126413795073921476454311968291589264286100598125865424430341029887 rfl
  have hInt119 : (6405968088314535064472308989987070581841247952239637964076992784859319233943513838329612720787195535611645850633187772100817875114816327010734693029116015282730063 : Int) * 1099511627776 ≤ (3497106449511 : Int) * 2014075494113023581750140611115168711574004038339166015785023450037932586040267707663699201461291354492146488874214976231241986627946595038003200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 883507100672924004056974614247711656025743963534188538352866161592873604771815786176956150789583228078351414952738521919273695038682308937405074134575569658970112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F02LogY) * q11EdgeS000G031082F02LogP6) / ((1 : Rat) - (q11EdgeS000G031082F02LogY ^ 2))))) + ((q11EdgeS000G031082F02LogUp - q11EdgeS000G031082F02LogDown) / q11EdgeS000G031082F02LogDown)) + ((q11EdgeS000G031082F02LogK : Rat) * L2.hi))) = N3.frac (3497106449511) 1099511627776 := root129_rup_cert (3497106449511 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G031082F02LogPositive.lo = N3.frac (3497106449467) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G031082F02LogPositive.hi = N3.frac (3497106449511) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3497106449467 : Int) * 1099511627776 = (3497106449467 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082F02LogY) * q11EdgeS000G031082F02LogP6) / ((1 : Rat) - (q11EdgeS000G031082F02LogY ^ 2))))) + ((q11EdgeS000G031082F02LogK : Rat) * L2.lo))) = q11EdgeS000G031082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3497106449511 : Int) * 1099511627776 = (3497106449511 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G031082F02LogY * q11EdgeS000G031082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082F02LogY) * q11EdgeS000G031082F02LogP6) / ((1 : Rat) - (q11EdgeS000G031082F02LogY ^ 2))))) + ((q11EdgeS000G031082F02LogUp - q11EdgeS000G031082F02LogDown) / q11EdgeS000G031082F02LogDown)) + ((q11EdgeS000G031082F02LogK : Rat) * L2.hi))) = q11EdgeS000G031082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G031082F02LogValue : QI := ⟨((3497106449467 : Rat) / 1099511627776), ((3497106449511 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082F02LogValue_exact : logI q11EdgeS000G031082F02LogArgument = q11EdgeS000G031082F02LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082F02LogArgument q11EdgeS000G031082F02LogK q11EdgeS000G031082F02LogPositive q11EdgeS000G031082F02LogValue q11EdgeS000G031082F02LogK_exact q11EdgeS000G031082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F02LogArgument = N3.frac (602232242649315587716935037484995836513039401) (25029205641900528618149519113985010025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt7 : (0 : Int) * 25029205641900528618149519113985010025000000 < (602232242649315587716935037484995836513039401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602232242649315587716935037484995836513039400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082F02LogPositive.lo = N3.frac (3497106449467) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G031082F02LogPositive.hi = N3.frac (3497106449511) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G031082F02LogValue.lo = N3.frac (3497106449467) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G031082F02LogValue.hi = N3.frac (3497106449511) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3497106449467 : Int) * 1099511627776 = (3497106449467 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G031082F02LogPositive.lo = q11EdgeS000G031082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3497106449511 : Int) * 1099511627776 = (3497106449511 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G031082F02LogPositive.hi = q11EdgeS000G031082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082F02AtanMagnitude : Rat := ((24538860738595898681549 : Rat) / 276688093550000000000)
def q11EdgeS000G031082F02AtanReduced : Rat := ((276688093550000000000 : Rat) / 24538860738595898681549)
def q11EdgeS000G031082F02AtanRatio : Rat := ((276688093550000000000 : Rat) / 24538860738595898681549)
def q11EdgeS000G031082F02AtanDown : Rat := ((387423467 : Rat) / 34359738368)
def q11EdgeS000G031082F02AtanUp : Rat := ((12397550945 : Rat) / 1099511627776)
def q11EdgeS000G031082F02AtanIndex : Nat := 0
theorem q11EdgeS000G031082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082F02AtanArgument = q11EdgeS000G031082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082F02AtanArgument = N3.frac (24538860738595898681549) (276688093550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (0 : Int) * 276688093550000000000 ≤ (24538860738595898681549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24538860738595898681549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082F02AtanMagnitude = N3.frac (24538860738595898681549) (276688093550000000000) := rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24538860738595898681549 : Int) * 276688093550000000000 = (24538860738595898681549 : Int) * 276688093550000000000 := rfl
  have hBridge11 : q11EdgeS000G031082F02AtanArgument = q11EdgeS000G031082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082F02AtanMagnitude = q11EdgeS000G031082F02AtanReduced := by
  have hBridge1 : q11EdgeS000G031082F02AtanMagnitude = N3.frac (24538860738595898681549) (276688093550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (1 : Int) * 276688093550000000000 < (24538860738595898681549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24262172645045898681548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24538860738595898681549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24538860738595898681549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 276688093550000000000 * (24538860738595898681549 : Int) = (276688093550000000000 : Int) * 1 * (24538860738595898681549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082F02AtanMagnitude) = N3.frac (276688093550000000000) (24538860738595898681549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082F02AtanReduced = N3.frac (276688093550000000000) (24538860738595898681549) := rfl
  have hInt14 : (24538860738595898681549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24538860738595898681549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (276688093550000000000 : Int) * 24538860738595898681549 = (276688093550000000000 : Int) * 24538860738595898681549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082F02AtanMagnitude) = q11EdgeS000G031082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082F02AtanIndex_exact : atIdx q11EdgeS000G031082F02AtanReduced = q11EdgeS000G031082F02AtanIndex := by
  have hBridge1 : q11EdgeS000G031082F02AtanReduced = N3.frac (276688093550000000000) (24538860738595898681549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24538860738595898681549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24538860738595898681548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (276688093550000000000 : Int) * 8 < (1 : Int) * 24538860738595898681549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22325355990195898681548 rfl
  have hBridge13 : q11EdgeS000G031082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082F02AtanIndex]
theorem q11EdgeS000G031082F02AtanRatio_exact : (q11EdgeS000G031082F02AtanReduced - (q11EdgeS000G031082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082F02AtanReduced * ((q11EdgeS000G031082F02AtanIndex : Rat) / 4)) = q11EdgeS000G031082F02AtanRatio := by
  have hBridge1 : q11EdgeS000G031082F02AtanReduced = N3.frac (276688093550000000000) (24538860738595898681549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24538860738595898681549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24538860738595898681549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((276688093550000000000 : Int) * 1 - (0 : Int) * 24538860738595898681549) * (24538860738595898681549 : Int) = (276688093550000000000 : Int) * 24538860738595898681549 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082F02AtanReduced - ((q11EdgeS000G031082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (276688093550000000000) (24538860738595898681549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24538860738595898681549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276688093550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24538860738595898681549 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082F02AtanReduced * ((q11EdgeS000G031082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082F02AtanReduced * ((q11EdgeS000G031082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24538860738595898681549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24538860738595898681549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (276688093550000000000 : Int) * 1 * (24538860738595898681549 : Int) = (276688093550000000000 : Int) * 24538860738595898681549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082F02AtanReduced - ((q11EdgeS000G031082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082F02AtanReduced * ((q11EdgeS000G031082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (276688093550000000000) (24538860738595898681549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082F02AtanRatio = N3.frac (276688093550000000000) (24538860738595898681549) := rfl
  have hInt35 : (24538860738595898681549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24538860738595898681549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (276688093550000000000 : Int) * 24538860738595898681549 = (276688093550000000000 : Int) * 24538860738595898681549 := rfl
  have hBridge38 : ((q11EdgeS000G031082F02AtanReduced - ((q11EdgeS000G031082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082F02AtanReduced * ((q11EdgeS000G031082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082F02AtanDown_exact : rdn q11EdgeS000G031082F02AtanRatio = q11EdgeS000G031082F02AtanDown := by
  have hBridge1 : q11EdgeS000G031082F02AtanRatio = N3.frac (276688093550000000000) (24538860738595898681549) := rfl
  have hInt2 : 0 < (24538860738595898681549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12397550944 : Int) * 24538860738595898681549 ≤ (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10934545510833839667744 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 < ((12397550944 : Int)+1) * 24538860738595898681549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13604315227762059013804 rfl
  have hBridge5 : (rdn q11EdgeS000G031082F02AtanRatio) = N3.frac (12397550944) 1099511627776 := root129_rdn_cert (12397550944 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12397550944 : Int) * 34359738368 = (387423467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082F02AtanRatio) = q11EdgeS000G031082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082F02AtanUp_exact : rup q11EdgeS000G031082F02AtanRatio = q11EdgeS000G031082F02AtanUp := by
  have hBridge1 : q11EdgeS000G031082F02AtanRatio = N3.frac (276688093550000000000) (24538860738595898681549) := rfl
  have hInt2 : 0 < (24538860738595898681549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12397550945 : Int)-1) * 24538860738595898681549 < (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10934545510833839667743 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 ≤ (12397550945 : Int) * 24538860738595898681549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13604315227762059013805 rfl
  have hBridge5 : (rup q11EdgeS000G031082F02AtanRatio) = N3.frac (12397550945) 1099511627776 := root129_rup_cert (12397550945 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082F02AtanUp = N3.frac (12397550945) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12397550945 : Int) * 1099511627776 = (12397550945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082F02AtanRatio) = q11EdgeS000G031082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082F02AtanH0 : Rat := ((7946635945189866310295172074776058975366816204919864875453445580668067647440790818658772388116366117414181437 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS000G031082F02AtanH1 : Rat := ((2243611425316713105425198670008048471044164234971920303017216980135693861881455010690907 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS000G031082F02AtanH2 : Rat := ((1140231112183275434340874289893837507321789745533055290737079815757 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS000G031082F02AtanH3 : Rat := ((137972217689384346857232939360339050038188175 : Rat) / (693 * 2 ^ 140))
def q11EdgeS000G031082F02AtanH4 : Rat := ((12985156955406483636863 : Rat) / (99 * 2 ^ 70))
def q11EdgeS000G031082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082F02AtanP1 : Rat := ((150096942782300089 : Rat) / (1 * 2 ^ 70))
def q11EdgeS000G031082F02AtanP2 : Rat := ((22529092232593066782449105249407921 : Rat) / (1 * 2 ^ 140))
def q11EdgeS000G031082F02AtanP3 : Rat := ((3381547867772682913094154813265154927259765795604969 : Rat) / (1 * 2 ^ 210))
def q11EdgeS000G031082F02AtanP4 : Rat := ((507559996824685254307414470228017365535032365750606194925721057542241 : Rat) / (1 * 2 ^ 280))
def q11EdgeS000G031082F02AtanP5 : Rat := ((76183203801979197472826231749453422708970387321792876849186425976439341631491255559449 : Rat) / (1 * 2 ^ 350))
def q11EdgeS000G031082F02AtanP6 : Rat := ((11434865982037978202878810042116805099181849392138835872648516925657489846340537220630808531836697490961 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS000G031082F02AtanH6_exact : hsum (-q11EdgeS000G031082F02AtanDown ^ 2) 6 0 = q11EdgeS000G031082F02AtanH6 := by
  have hBridge1 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (387423467 : Int) * (387423467 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02AtanDown ^ 2) = (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) := pow_two q11EdgeS000G031082F02AtanDown
  have hBridge8 : (q11EdgeS000G031082F02AtanDown ^ 2) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F02AtanDown ^ 2)) = N3.frac (-150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082F02AtanH5_exact : hsum (-q11EdgeS000G031082F02AtanDown ^ 2) 5 1 = q11EdgeS000G031082F02AtanH5 := by
  have hBridge1 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (387423467 : Int) * (387423467 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02AtanDown ^ 2) = (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) := pow_two q11EdgeS000G031082F02AtanDown
  have hBridge8 : (q11EdgeS000G031082F02AtanDown ^ 2) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F02AtanDown ^ 2)) = N3.frac (-150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-150096942782300089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH6)) = q11EdgeS000G031082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F02AtanDown ^ 2) 5 0 q11EdgeS000G031082F02AtanH6 q11EdgeS000G031082F02AtanH5 q11EdgeS000G031082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_263dd7a5869572b6 : q11EdgeS000G031082F02AtanH4 = N3.frac (12985156955406483636863) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanH4_exact : hsum (-q11EdgeS000G031082F02AtanDown ^ 2) 4 2 = q11EdgeS000G031082F02AtanH4 := by
  have hBridge1 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (387423467 : Int) * (387423467 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02AtanDown ^ 2) = (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) := pow_two q11EdgeS000G031082F02AtanDown
  have hBridge8 : (q11EdgeS000G031082F02AtanDown ^ 2) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F02AtanDown ^ 2)) = N3.frac (-150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F02AtanH4 = N3.frac (12985156955406483636863) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_263dd7a5869572b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-150096942782300089 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-150096942782300089 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH5) = N3.frac (-150096942782300089) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-150096942782300089 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12985156955406483636863 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH5)) = N3.frac (12985156955406483636863) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12985156955406483636863 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12985156955406483636863 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH5)) = q11EdgeS000G031082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F02AtanDown ^ 2) 4 1 q11EdgeS000G031082F02AtanH5 q11EdgeS000G031082F02AtanH4 q11EdgeS000G031082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ece30617cb4c03ec : q11EdgeS000G031082F02AtanH3 = N3.frac (137972217689384346857232939360339050038188175) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanH3_exact : hsum (-q11EdgeS000G031082F02AtanDown ^ 2) 3 3 = q11EdgeS000G031082F02AtanH3 := by
  have hBridge1 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (387423467 : Int) * (387423467 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02AtanDown ^ 2) = (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) := pow_two q11EdgeS000G031082F02AtanDown
  have hBridge8 : (q11EdgeS000G031082F02AtanDown ^ 2) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F02AtanDown ^ 2)) = N3.frac (-150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F02AtanH3 = N3.frac (137972217689384346857232939360339050038188175) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ece30617cb4c03ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F02AtanH4 = N3.frac (12985156955406483636863) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_263dd7a5869572b6
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-150096942782300089 : Int) * (12985156955406483636863 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-1949032360554833002759635953240968580807 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH4) = N3.frac (-1949032360554833002759635953240968580807) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-1949032360554833002759635953240968580807 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (137972217689384346857232939360339050038188175 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH4)) = N3.frac (137972217689384346857232939360339050038188175) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (137972217689384346857232939360339050038188175 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (137972217689384346857232939360339050038188175 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH4)) = q11EdgeS000G031082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F02AtanDown ^ 2) 3 2 q11EdgeS000G031082F02AtanH4 q11EdgeS000G031082F02AtanH3 q11EdgeS000G031082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d27befc1bfe1ada0 : q11EdgeS000G031082F02AtanH2 = N3.frac (1140231112183275434340874289893837507321789745533055290737079815757) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanH2_exact : hsum (-q11EdgeS000G031082F02AtanDown ^ 2) 2 4 = q11EdgeS000G031082F02AtanH2 := by
  have hBridge1 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (387423467 : Int) * (387423467 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02AtanDown ^ 2) = (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) := pow_two q11EdgeS000G031082F02AtanDown
  have hBridge8 : (q11EdgeS000G031082F02AtanDown ^ 2) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F02AtanDown ^ 2)) = N3.frac (-150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F02AtanH2 = N3.frac (1140231112183275434340874289893837507321789745533055290737079815757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d27befc1bfe1ada0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F02AtanH3 = N3.frac (137972217689384346857232939360339050038188175) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_ece30617cb4c03ec
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-150096942782300089 : Int) * (137972217689384346857232939360339050038188175 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-20709208064070574503870723681278526249241870203110912701247575 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH3) = N3.frac (-20709208064070574503870723681278526249241870203110912701247575) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-20709208064070574503870723681278526249241870203110912701247575 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1140231112183275434340874289893837507321789745533055290737079815757 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH3)) = N3.frac (1140231112183275434340874289893837507321789745533055290737079815757) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1140231112183275434340874289893837507321789745533055290737079815757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1140231112183275434340874289893837507321789745533055290737079815757 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH3)) = q11EdgeS000G031082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F02AtanDown ^ 2) 2 3 q11EdgeS000G031082F02AtanH3 q11EdgeS000G031082F02AtanH2 q11EdgeS000G031082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf743d7061207669 : q11EdgeS000G031082F02AtanH1 = N3.frac (2243611425316713105425198670008048471044164234971920303017216980135693861881455010690907) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanH1_exact : hsum (-q11EdgeS000G031082F02AtanDown ^ 2) 1 5 = q11EdgeS000G031082F02AtanH1 := by
  have hBridge1 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (387423467 : Int) * (387423467 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02AtanDown ^ 2) = (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) := pow_two q11EdgeS000G031082F02AtanDown
  have hBridge8 : (q11EdgeS000G031082F02AtanDown ^ 2) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F02AtanDown ^ 2)) = N3.frac (-150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F02AtanH1 = N3.frac (2243611425316713105425198670008048471044164234971920303017216980135693861881455010690907) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_bf743d7061207669
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F02AtanH2 = N3.frac (1140231112183275434340874289893837507321789745533055290737079815757) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_d27befc1bfe1ada0
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-150096942782300089 : Int) * (1140231112183275434340874289893837507321789745533055290737079815757 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-171145204003971486779832373115866127815664133300844028626353112740587530560804702373 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH2) = N3.frac (-171145204003971486779832373115866127815664133300844028626353112740587530560804702373) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-171145204003971486779832373115866127815664133300844028626353112740587530560804702373 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2243611425316713105425198670008048471044164234971920303017216980135693861881455010690907 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH2)) = N3.frac (2243611425316713105425198670008048471044164234971920303017216980135693861881455010690907) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2243611425316713105425198670008048471044164234971920303017216980135693861881455010690907 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2243611425316713105425198670008048471044164234971920303017216980135693861881455010690907 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH2)) = q11EdgeS000G031082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F02AtanDown ^ 2) 1 4 q11EdgeS000G031082F02AtanH2 q11EdgeS000G031082F02AtanH1 q11EdgeS000G031082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f728f787b8fa2868 : q11EdgeS000G031082F02AtanH0 = N3.frac (7946635945189866310295172074776058975366816204919864875453445580668067647440790818658772388116366117414181437) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanH0_exact : hsum (-q11EdgeS000G031082F02AtanDown ^ 2) 0 6 = q11EdgeS000G031082F02AtanH0 := by
  have hBridge1 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (387423467 : Int) * (387423467 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082F02AtanDown ^ 2) = (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) := pow_two q11EdgeS000G031082F02AtanDown
  have hBridge8 : (q11EdgeS000G031082F02AtanDown ^ 2) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082F02AtanDown ^ 2)) = N3.frac (-150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082F02AtanH0 = N3.frac (7946635945189866310295172074776058975366816204919864875453445580668067647440790818658772388116366117414181437) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f728f787b8fa2868
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082F02AtanH1 = N3.frac (2243611425316713105425198670008048471044164234971920303017216980135693861881455010690907) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_bf743d7061207669
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-150096942782300089 : Int) * (2243611425316713105425198670008048471044164234971920303017216980135693861881455010690907 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-336759215731477436322327445672274493281482548229218297299747807620118205809041303841898410219386497590723 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH1) = N3.frac (-336759215731477436322327445672274493281482548229218297299747807620118205809041303841898410219386497590723) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-336759215731477436322327445672274493281482548229218297299747807620118205809041303841898410219386497590723 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7946635945189866310295172074776058975366816204919864875453445580668067647440790818658772388116366117414181437 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH1)) = N3.frac (7946635945189866310295172074776058975366816204919864875453445580668067647440790818658772388116366117414181437) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7946635945189866310295172074776058975366816204919864875453445580668067647440790818658772388116366117414181437 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7946635945189866310295172074776058975366816204919864875453445580668067647440790818658772388116366117414181437 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082F02AtanDown ^ 2)) * q11EdgeS000G031082F02AtanH1)) = q11EdgeS000G031082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082F02AtanDown ^ 2) 0 5 q11EdgeS000G031082F02AtanH1 q11EdgeS000G031082F02AtanH0 q11EdgeS000G031082F02AtanH1_exact hBridge33
theorem q11EdgeS000G031082F02AtanP0_exact : (q11EdgeS000G031082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082F02AtanP0 := by
  have hBridge1 : q11EdgeS000G031082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_24815e72c8d5f9fc : q11EdgeS000G031082F02AtanP1 = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanP1_exact : (q11EdgeS000G031082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082F02AtanP1 := by
  have hBridge1 : q11EdgeS000G031082F02AtanP1 = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_24815e72c8d5f9fc
  have hBridge2 : q11EdgeS000G031082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (387423467 : Int) * (387423467 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F02AtanDown ^ 2) = (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) := pow_two q11EdgeS000G031082F02AtanDown
  have hBridge10 : (q11EdgeS000G031082F02AtanDown ^ 2) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (150096942782300089 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F02AtanP0 * (q11EdgeS000G031082F02AtanDown ^ 2)) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150096942782300089 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (150096942782300089 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F02AtanP0 * (q11EdgeS000G031082F02AtanDown ^ 2)) = q11EdgeS000G031082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F02AtanDown ^ 2) 0 q11EdgeS000G031082F02AtanP0 q11EdgeS000G031082F02AtanP1 q11EdgeS000G031082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3a34cebd421bc6a8 : q11EdgeS000G031082F02AtanP2 = N3.frac (22529092232593066782449105249407921) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanP2_exact : (q11EdgeS000G031082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082F02AtanP2 := by
  have hBridge1 : q11EdgeS000G031082F02AtanP2 = N3.frac (22529092232593066782449105249407921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3a34cebd421bc6a8
  have hBridge2 : q11EdgeS000G031082F02AtanP1 = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_24815e72c8d5f9fc
  have hBridge3 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (387423467 : Int) * (387423467 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F02AtanDown ^ 2) = (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) := pow_two q11EdgeS000G031082F02AtanDown
  have hBridge10 : (q11EdgeS000G031082F02AtanDown ^ 2) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150096942782300089 : Int) * (150096942782300089 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (22529092232593066782449105249407921 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F02AtanP1 * (q11EdgeS000G031082F02AtanDown ^ 2)) = N3.frac (22529092232593066782449105249407921) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22529092232593066782449105249407921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (22529092232593066782449105249407921 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F02AtanP1 * (q11EdgeS000G031082F02AtanDown ^ 2)) = q11EdgeS000G031082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F02AtanDown ^ 2) 1 q11EdgeS000G031082F02AtanP1 q11EdgeS000G031082F02AtanP2 q11EdgeS000G031082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_733bde23650c1581 : q11EdgeS000G031082F02AtanP3 = N3.frac (3381547867772682913094154813265154927259765795604969) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanP3_exact : (q11EdgeS000G031082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082F02AtanP3 := by
  have hBridge1 : q11EdgeS000G031082F02AtanP3 = N3.frac (3381547867772682913094154813265154927259765795604969) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_733bde23650c1581
  have hBridge2 : q11EdgeS000G031082F02AtanP2 = N3.frac (22529092232593066782449105249407921) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3a34cebd421bc6a8
  have hBridge3 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (387423467 : Int) * (387423467 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F02AtanDown ^ 2) = (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) := pow_two q11EdgeS000G031082F02AtanDown
  have hBridge10 : (q11EdgeS000G031082F02AtanDown ^ 2) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22529092232593066782449105249407921 : Int) * (150096942782300089 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (3381547867772682913094154813265154927259765795604969 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F02AtanP2 * (q11EdgeS000G031082F02AtanDown ^ 2)) = N3.frac (3381547867772682913094154813265154927259765795604969) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3381547867772682913094154813265154927259765795604969 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (3381547867772682913094154813265154927259765795604969 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F02AtanP2 * (q11EdgeS000G031082F02AtanDown ^ 2)) = q11EdgeS000G031082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F02AtanDown ^ 2) 2 q11EdgeS000G031082F02AtanP2 q11EdgeS000G031082F02AtanP3 q11EdgeS000G031082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_40205c2670fffbd2 : q11EdgeS000G031082F02AtanP4 = N3.frac (507559996824685254307414470228017365535032365750606194925721057542241) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanP4_exact : (q11EdgeS000G031082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082F02AtanP4 := by
  have hBridge1 : q11EdgeS000G031082F02AtanP4 = N3.frac (507559996824685254307414470228017365535032365750606194925721057542241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_40205c2670fffbd2
  have hBridge2 : q11EdgeS000G031082F02AtanP3 = N3.frac (3381547867772682913094154813265154927259765795604969) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_733bde23650c1581
  have hBridge3 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (387423467 : Int) * (387423467 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F02AtanDown ^ 2) = (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) := pow_two q11EdgeS000G031082F02AtanDown
  have hBridge10 : (q11EdgeS000G031082F02AtanDown ^ 2) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3381547867772682913094154813265154927259765795604969 : Int) * (150096942782300089 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (507559996824685254307414470228017365535032365750606194925721057542241 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F02AtanP3 * (q11EdgeS000G031082F02AtanDown ^ 2)) = N3.frac (507559996824685254307414470228017365535032365750606194925721057542241) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (507559996824685254307414470228017365535032365750606194925721057542241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (507559996824685254307414470228017365535032365750606194925721057542241 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F02AtanP3 * (q11EdgeS000G031082F02AtanDown ^ 2)) = q11EdgeS000G031082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F02AtanDown ^ 2) 3 q11EdgeS000G031082F02AtanP3 q11EdgeS000G031082F02AtanP4 q11EdgeS000G031082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fa95077ce12809da : q11EdgeS000G031082F02AtanP5 = N3.frac (76183203801979197472826231749453422708970387321792876849186425976439341631491255559449) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanP5_exact : (q11EdgeS000G031082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082F02AtanP5 := by
  have hBridge1 : q11EdgeS000G031082F02AtanP5 = N3.frac (76183203801979197472826231749453422708970387321792876849186425976439341631491255559449) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_fa95077ce12809da
  have hBridge2 : q11EdgeS000G031082F02AtanP4 = N3.frac (507559996824685254307414470228017365535032365750606194925721057542241) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_40205c2670fffbd2
  have hBridge3 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (387423467 : Int) * (387423467 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F02AtanDown ^ 2) = (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) := pow_two q11EdgeS000G031082F02AtanDown
  have hBridge10 : (q11EdgeS000G031082F02AtanDown ^ 2) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (507559996824685254307414470228017365535032365750606194925721057542241 : Int) * (150096942782300089 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (76183203801979197472826231749453422708970387321792876849186425976439341631491255559449 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F02AtanP4 * (q11EdgeS000G031082F02AtanDown ^ 2)) = N3.frac (76183203801979197472826231749453422708970387321792876849186425976439341631491255559449) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76183203801979197472826231749453422708970387321792876849186425976439341631491255559449 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (76183203801979197472826231749453422708970387321792876849186425976439341631491255559449 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F02AtanP4 * (q11EdgeS000G031082F02AtanDown ^ 2)) = q11EdgeS000G031082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F02AtanDown ^ 2) 4 q11EdgeS000G031082F02AtanP4 q11EdgeS000G031082F02AtanP5 q11EdgeS000G031082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_08479ce27869ccdd : q11EdgeS000G031082F02AtanP6 = N3.frac (11434865982037978202878810042116805099181849392138835872648516925657489846340537220630808531836697490961) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanP6_exact : (q11EdgeS000G031082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082F02AtanP6 := by
  have hBridge1 : q11EdgeS000G031082F02AtanP6 = N3.frac (11434865982037978202878810042116805099181849392138835872648516925657489846340537220630808531836697490961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_08479ce27869ccdd
  have hBridge2 : q11EdgeS000G031082F02AtanP5 = N3.frac (76183203801979197472826231749453422708970387321792876849186425976439341631491255559449) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_fa95077ce12809da
  have hBridge3 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (387423467 : Int) * (387423467 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (150096942782300089 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082F02AtanDown ^ 2) = (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanDown) := pow_two q11EdgeS000G031082F02AtanDown
  have hBridge10 : (q11EdgeS000G031082F02AtanDown ^ 2) = N3.frac (150096942782300089) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76183203801979197472826231749453422708970387321792876849186425976439341631491255559449 : Int) * (150096942782300089 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (11434865982037978202878810042116805099181849392138835872648516925657489846340537220630808531836697490961 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082F02AtanP5 * (q11EdgeS000G031082F02AtanDown ^ 2)) = N3.frac (11434865982037978202878810042116805099181849392138835872648516925657489846340537220630808531836697490961) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11434865982037978202878810042116805099181849392138835872648516925657489846340537220630808531836697490961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (11434865982037978202878810042116805099181849392138835872648516925657489846340537220630808531836697490961 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082F02AtanP5 * (q11EdgeS000G031082F02AtanDown ^ 2)) = q11EdgeS000G031082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082F02AtanDown ^ 2) 5 q11EdgeS000G031082F02AtanP5 q11EdgeS000G031082F02AtanP6 q11EdgeS000G031082F02AtanP5_exact hBridge19
def q11EdgeS000G031082F02AtanSeries : QI := ⟨((47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493 : Rat) / (45045 * 2 ^ 455)), ((47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS000G031082F02AtanShifted : QI := ⟨((47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493 : Rat) / (45045 * 2 ^ 455)), ((47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS000G031082F02AtanPositive : QI := ⟨((124656810535270830328622445883119554286544235879384938193411548239757826090456635356471672940606239775520461779032814193741121644205528217739759225197880601 : Rat) / (859165191650390625 * 2 ^ 455)), ((124656810535343528732621125667469084918227549944927671222765478484697251168005193262211412619123809251547949810281840486880413833326006299421588340558732007 : Rat) / (859165191650390625 * 2 ^ 455))⟩
def q11EdgeS000G031082F02AtanValue : QI := ⟨((1714711800589 : Rat) / 1099511627776), ((1714711800591 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2fd677493c0637e8 : q11EdgeS000G031082F02AtanSeries.lo = N3.frac (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42a503109b0cdc36 : q11EdgeS000G031082F02AtanSeries.hi = N3.frac (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanSeries_exact : atser q11EdgeS000G031082F02AtanRatio = q11EdgeS000G031082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082F02AtanRatio q11EdgeS000G031082F02AtanDown q11EdgeS000G031082F02AtanUp q11EdgeS000G031082F02AtanH0 q11EdgeS000G031082F02AtanP6 q11EdgeS000G031082F02AtanSeries
    q11EdgeS000G031082F02AtanDown_exact q11EdgeS000G031082F02AtanUp_exact q11EdgeS000G031082F02AtanH0_exact q11EdgeS000G031082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F02AtanDown = N3.frac (387423467) (34359738368) := rfl
  have hBridge5 : q11EdgeS000G031082F02AtanUp = N3.frac (12397550945) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G031082F02AtanH0 = N3.frac (7946635945189866310295172074776058975366816204919864875453445580668067647440790818658772388116366117414181437) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f728f787b8fa2868
  have hBridge7 : q11EdgeS000G031082F02AtanP6 = N3.frac (11434865982037978202878810042116805099181849392138835872648516925657489846340537220630808531836697490961) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_08479ce27869ccdd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (387423467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 387423467 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (387423467 : Int) * (7946635945189866310295172074776058975366816204919864875453445580668067647440790818658772388116366117414181437 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (3078713248872279979201053358571324016833079530861836507219697083958250944162044856186549888567912160649931247289582079 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanH0) = N3.frac (3078713248872279979201053358571324016833079530861836507219697083958250944162044856186549888567912160649931247289582079) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (387423467 : Int) * (11434865982037978202878810042116805099181849392138835872648516925657489846340537220630808531836697490961 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (4430135423441513241029737967351308650488310954974270339125458899746405970786548192659331768417353219778311781787 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanP6) = N3.frac (4430135423441513241029737967351308650488310954974270339125458899746405970786548192659331768417353219778311781787) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4430135423441513241029737967351308650488310954974270339125458899746405970786548192659331768417353219778311781787 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (4430135423441513241029737967351308650488310954974270339125458899746405970786548192659331768417353219778311781787 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanP6) / (13 : Rat)) = N3.frac (4430135423441513241029737967351308650488310954974270339125458899746405970786548192659331768417353219778311781787) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((3078713248872279979201053358571324016833079530861836507219697083958250944162044856186549888567912160649931247289582079 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (4430135423441513241029737967351308650488310954974270339125458899746405970786548192659331768417353219778311781787 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanH0) - ((q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanP6) / (13 : Rat))) = N3.frac (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((3078713248872279979201053358571324016833079530861836507219697083958250944162044856186549888567912160649931247289582079 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (4430135423441513241029737967351308650488310954974270339125458899746405970786548192659331768417353219778311781787 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (47251139834733794420249608938104061111999267666132772866702623648508892542075330123985811207011746459778122817110240039355487175981406492403 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanH0) + ((q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanP6) / (13 : Rat))) = N3.frac (47251139834733794420249608938104061111999267666132772866702623648508892542075330123985811207011746459778122817110240039355487175981406492403) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12397550945 : Int) * 34359738368 - (387423467 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS000G031082F02AtanUp - q11EdgeS000G031082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((47251139834733794420249608938104061111999267666132772866702623648508892542075330123985811207011746459778122817110240039355487175981406492403 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanH0) + ((q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G031082F02AtanUp - q11EdgeS000G031082F02AtanDown)) = N3.frac (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082F02AtanSeries.lo = N3.frac (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2fd677493c0637e8
  have hBridge52 : q11EdgeS000G031082F02AtanSeries.hi = N3.frac (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_42a503109b0cdc36
  have hInt53 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanH0) - ((q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanP6) / (13 : Rat))) = q11EdgeS000G031082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanH0) + ((q11EdgeS000G031082F02AtanDown * q11EdgeS000G031082F02AtanP6) / (13 : Rat))) + (q11EdgeS000G031082F02AtanUp - q11EdgeS000G031082F02AtanDown)) = q11EdgeS000G031082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e94e4447c74c9659 : q11EdgeS000G031082F02AtanShifted.lo = N3.frac (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33f5c071e28f28a4 : q11EdgeS000G031082F02AtanShifted.hi = N3.frac (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanShifted_exact : atanS q11EdgeS000G031082F02AtanReduced = q11EdgeS000G031082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082F02AtanReduced q11EdgeS000G031082F02AtanRatio q11EdgeS000G031082F02AtanIndex q11EdgeS000G031082F02AtanSeries q11EdgeS000G031082F02AtanShifted
    q11EdgeS000G031082F02AtanIndex_exact q11EdgeS000G031082F02AtanRatio_exact q11EdgeS000G031082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F02AtanSeries.lo = N3.frac (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_2fd677493c0637e8
  have hBridge5 : q11EdgeS000G031082F02AtanSeries.hi = N3.frac (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_42a503109b0cdc36
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082F02AtanSeries.lo) = N3.frac (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963 : Int) * 1) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963 : Int) * 1 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082F02AtanSeries.hi) = N3.frac (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082F02AtanShifted.lo = N3.frac (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e94e4447c74c9659
  have hBridge17 : q11EdgeS000G031082F02AtanShifted.hi = N3.frac (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_33f5c071e28f28a4
  have hInt18 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082F02AtanSeries.lo) = q11EdgeS000G031082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082F02AtanSeries.hi) = q11EdgeS000G031082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_78d04052a8f80cde : q11EdgeS000G031082F02AtanPositive.lo = N3.frac (124656810535270830328622445883119554286544235879384938193411548239757826090456635356471672940606239775520461779032814193741121644205528217739759225197880601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_356cdf497f685d54 : q11EdgeS000G031082F02AtanPositive.hi = N3.frac (124656810535343528732621125667469084918227549944927671222765478484697251168005193262211412619123809251547949810281840486880413833326006299421588340558732007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS000G031082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082F02AtanPositive_exact : atanP q11EdgeS000G031082F02AtanMagnitude = q11EdgeS000G031082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082F02AtanMagnitude q11EdgeS000G031082F02AtanReduced q11EdgeS000G031082F02AtanShifted q11EdgeS000G031082F02AtanPositive
    q11EdgeS000G031082F02AtanReduced_exact q11EdgeS000G031082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F02AtanMagnitude = N3.frac (24538860738595898681549) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (1 : Int) * 276688093550000000000 < (24538860738595898681549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24262172645045898681548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082F02AtanShifted.lo = N3.frac (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e94e4447c74c9659
  have hBridge24 : q11EdgeS000G031082F02AtanShifted.hi = N3.frac (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_33f5c071e28f28a4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (47251139838545284482861672699997056318442297616733795451550757731411549179916688058864485712316789401763015617873087546000885854357753566963 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (124656810535270830328622445883119554286544235879384938193411548239757826090456635356471672940606239775520461779032814193741121644205528217739759225197880601 : Int) * 100000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082F02AtanShifted.hi) = N3.frac (124656810535270830328622445883119554286544235879384938193411548239757826090456635356471672940606239775520461779032814193741121644205528217739759225197880601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) - (47251139834733794420249578237265576662312507330048659122133675764513974570381879984555635964418368908999147687941084907097674112280758708493 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) = (124656810535343528732621125667469084918227549944927671222765478484697251168005193262211412619123809251547949810281840486880413833326006299421588340558732007 : Int) * 200000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082F02AtanShifted.lo) = N3.frac (124656810535343528732621125667469084918227549944927671222765478484697251168005193262211412619123809251547949810281840486880413833326006299421588340558732007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082F02AtanPositive.lo = N3.frac (124656810535270830328622445883119554286544235879384938193411548239757826090456635356471672940606239775520461779032814193741121644205528217739759225197880601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_78d04052a8f80cde
  have hBridge46 : q11EdgeS000G031082F02AtanPositive.hi = N3.frac (124656810535343528732621125667469084918227549944927671222765478484697251168005193262211412619123809251547949810281840486880413833326006299421588340558732007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_356cdf497f685d54
  have hInt47 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (124656810535270830328622445883119554286544235879384938193411548239757826090456635356471672940606239775520461779032814193741121644205528217739759225197880601 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (124656810535270830328622445883119554286544235879384938193411548239757826090456635356471672940606239775520461779032814193741121644205528217739759225197880601 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082F02AtanShifted.hi) = q11EdgeS000G031082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (124656810535343528732621125667469084918227549944927671222765478484697251168005193262211412619123809251547949810281840486880413833326006299421588340558732007 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) = (124656810535343528732621125667469084918227549944927671222765478484697251168005193262211412619123809251547949810281840486880413833326006299421588340558732007 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082F02AtanShifted.lo) = q11EdgeS000G031082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082F02AtanValue_exact : atanI q11EdgeS000G031082F02AtanArgument = q11EdgeS000G031082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082F02AtanArgument q11EdgeS000G031082F02AtanMagnitude q11EdgeS000G031082F02AtanPositive q11EdgeS000G031082F02AtanValue
    q11EdgeS000G031082F02AtanMagnitude_exact q11EdgeS000G031082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F02AtanArgument = N3.frac (24538860738595898681549) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (0 : Int) * 276688093550000000000 ≤ (24538860738595898681549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24538860738595898681549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082F02AtanPositive.lo = N3.frac (124656810535270830328622445883119554286544235879384938193411548239757826090456635356471672940606239775520461779032814193741121644205528217739759225197880601) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_78d04052a8f80cde
  have hBridge10 : q11EdgeS000G031082F02AtanPositive.hi = N3.frac (124656810535343528732621125667469084918227549944927671222765478484697251168005193262211412619123809251547949810281840486880413833326006299421588340558732007) (((859165191650390625 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_356cdf497f685d54
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1714711800589 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) ≤ (124656810535270830328622445883119554286544235879384938193411548239757826090456635356471672940606239775520461779032814193741121644205528217739759225197880601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 62811954415470476119241174746352055505346104264141145753200862328065150746582696917991925441661881565470216585950574727241408842705948451634255310803173376 rfl
  have hInt13 : (124656810535270830328622445883119554286544235879384938193411548239757826090456635356471672940606239775520461779032814193741121644205528217739759225197880601 : Int) * 1099511627776 < ((1714711800589 : Int)+1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17120785662399671304573012085472075964282252894453195129073859405557644011884123043502888717033137503583855156613536564301721358370582748365744689196826623 rfl
  have hBridge14 : (rdn q11EdgeS000G031082F02AtanPositive.lo) = N3.frac (1714711800589) 1099511627776 := root129_rdn_cert (1714711800589 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1714711800591 : Int)-1) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) < (124656810535343528732621125667469084918227549944927671222765478484697251168005193262211412619123809251547949810281840486880413833326006299421588340558732007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 62811954854906005740564062098222091178844493098286238107431794127452290609410624293844864485121637855390598827992959400037572006947235603114070347121426431 rfl
  have hInt17 : (124656810535343528732621125667469084918227549944927671222765478484697251168005193262211412619123809251547949810281840486880413833326006299421588340558732007 : Int) * 1099511627776 ≤ (1714711800591 : Int) * ((859165191650390625 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17120785222964141683250124733602040290783864060308102774842927606170504149056195667649949673573381213663472914571151891505558194129295596885929652878573568 rfl
  have hBridge18 : (rup q11EdgeS000G031082F02AtanPositive.hi) = N3.frac (1714711800591) 1099511627776 := root129_rup_cert (1714711800591 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082F02AtanValue.lo = N3.frac (1714711800589) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G031082F02AtanValue.hi = N3.frac (1714711800591) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714711800589 : Int) * 1099511627776 = (1714711800589 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082F02AtanPositive.lo) = q11EdgeS000G031082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714711800591 : Int) * 1099511627776 = (1714711800591 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082F02AtanPositive.hi) = q11EdgeS000G031082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082F02 : EV := ⟨⟨((819580497263 : Rat) / 274877906944), ((3278321989161 : Rat) / 1099511627776)⟩, ⟨((3497106449467 : Rat) / 2199023255552), ((3497106449511 : Rat) / 2199023255552)⟩, ⟨((1714711800589 : Rat) / 1099511627776), ((1714711800591 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G031082F02AtU_exact : edge q11EdgeS000G031082F02U q11EdgeS000G031082Y = q11EdgeS000G031082F02 := by
  refine q11Edge082_exact q11EdgeS000G031082F02U q11EdgeS000G031082Y q11EdgeS000G031082F02LogArgument q11EdgeS000G031082F02AtanArgument q11EdgeS000G031082F02LogValue q11EdgeS000G031082F02AtanValue q11EdgeS000G031082F02
    q11EdgeS000G031082F02LogArgument_exact q11EdgeS000G031082F02AtanArgument_exact q11EdgeS000G031082F02LogValue_exact q11EdgeS000G031082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082F02U = N3.frac (24538860738595898681549) (5002919711718401005000) := rfl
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
  have hInt18 : (0 : Int) * 5002919711718401005000 ≤ (24538860738595898681549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24538860738595898681549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082F02LogValue.lo = N3.frac (3497106449467) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G031082F02LogValue.hi = N3.frac (3497106449511) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3497106449467 : Int) * (2199023255552 : Int) = (3497106449467 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.lo) = N3.frac (3497106449467) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3497106449511 : Int) * (2199023255552 : Int) = (3497106449511 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.hi) = N3.frac (3497106449511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082F02AtanValue.lo = N3.frac (1714711800589) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G031082F02AtanValue.hi = N3.frac (1714711800591) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3497106449467 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298083193915 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.lo) - (1 : Rat)) = N3.frac (1298083193915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24538860738595898681549 : Int) * (1298083193915 : Int) * (2200307358345654300455785725952000 : Int) = (6370696544518392014612972679914867 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.lo) - (1 : Rat))) = N3.frac (6370696544518392014612972679914867) (2200307358345654300455785725952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (1714711800589 : Int) * (8594950618537712111155412992 : Int) = (741313029832278401720234375 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082F02AtanValue.lo) = N3.frac (741313029832278401720234375) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6370696544518392014612972679914867 : Int) * 8594950618537712111155412992 + (741313029832278401720234375 : Int) * 2200307358345654300455785725952000) * (2200307358345654300455785725952000 : Int) = (6560472680155455285453352679914867 : Int) * 2200307358345654300455785725952000 * 8594950618537712111155412992 := rfl
  have hBridge57 : ((q11EdgeS000G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F02AtanValue.lo)) = N3.frac (6560472680155455285453352679914867) (2200307358345654300455785725952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3497106449511 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1298083193959 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.hi) - (1 : Rat)) = N3.frac (1298083193959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24538860738595898681549 : Int) * (1298083193959 : Int) * (11001536791728271502278928629760000 : Int) = (31853482723671669945563082941562491 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.hi) - (1 : Rat))) = N3.frac (31853482723671669945563082941562491) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (1714711800591 : Int) * (8594950618537712111155412992 : Int) = (741313029833143052012578125 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082F02AtanValue.hi) = N3.frac (741313029833143052012578125) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31853482723671669945563082941562491 : Int) * 8594950618537712111155412992 + (741313029833143052012578125 : Int) * 11001536791728271502278928629760000) * (11001536791728271502278928629760000 : Int) = (32802363401858093052139182941562491 : Int) * 11001536791728271502278928629760000 * 8594950618537712111155412992 := rfl
  have hBridge77 : ((q11EdgeS000G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F02AtanValue.hi)) = N3.frac (32802363401858093052139182941562491) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2200307358345654300455785725952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3278321989052 : Int) * 2200307358345654300455785725952000 ≤ (6560472680155455285453352679914867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224915224609447925336899995041792 rfl
  have hInt80 : (6560472680155455285453352679914867 : Int) * 1099511627776 < ((3278321989052 : Int)+1) * 2200307358345654300455785725952000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1975392133736206375118885730910207 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F02AtanValue.lo))) = N3.frac (3278321989052) 1099511627776 := root129_rdn_cert (3278321989052 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11001536791728271502278928629760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3278321989161 : Int)-1) * 11001536791728271502278928629760000 < (32802363401858093052139182941562491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1329049157230296319549990833750015 rfl
  have hInt84 : (32802363401858093052139182941562491 : Int) * 1099511627776 ≤ (3278321989161 : Int) * 11001536791728271502278928629760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9672487634497975182728937796009984 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F02AtanValue.hi))) = N3.frac (3278321989161) 1099511627776 := root129_rup_cert (3278321989161 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082F02.g.lo = N3.frac (819580497263) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3278321989052 : Int) * 274877906944 = (819580497263 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F02AtanValue.lo))) = q11EdgeS000G031082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082F02.g.hi = N3.frac (3278321989161) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3278321989161 : Int) * 1099511627776 = (3278321989161 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082F02AtanValue.hi))) = q11EdgeS000G031082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082F02.l.lo = N3.frac (3497106449467) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3497106449467 : Int) * 2199023255552 = (3497106449467 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.lo) = q11EdgeS000G031082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082F02.l.hi = N3.frac (3497106449511) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3497106449511 : Int) * 2199023255552 = (3497106449511 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082F02LogValue.hi) = q11EdgeS000G031082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082F02.a.lo = N3.frac (1714711800589) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1714711800589 : Int) * 1099511627776 = (1714711800589 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G031082F02AtanValue.lo = q11EdgeS000G031082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082F02.a.hi = N3.frac (1714711800591) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1714711800591 : Int) * 1099511627776 = (1714711800591 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G031082F02AtanValue.hi = q11EdgeS000G031082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082F02_exact : edge (q11EdgeS000G031082X + frequencyEdge 2) q11EdgeS000G031082Y = q11EdgeS000G031082F02 := by
  rw [q11EdgeS000G031082F02U_exact]
  exact q11EdgeS000G031082F02AtU_exact

end Li2Lean.P0.Q11Data
end
