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
def q11EdgeS000G031082P00U : Rat := ((10780831531370295917799 : Rat) / 5002919711718401005000)
def q11EdgeS000G031082P00LogArgument : Rat := ((116302884808900333325555705707276603765004401 : Rat) / 25029205641900528618149519113985010025000000)
def q11EdgeS000G031082P00AtanArgument : Rat := ((10780831531370295917799 : Rat) / 276688093550000000000)
theorem q11EdgeS000G031082P00U_exact : q11EdgeS000G031082X - pinnedEdge 0 = q11EdgeS000G031082P00U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 32 - (8 : Int) * 5002919711718401005000) * (5002919711718401005000 : Int) = (10780831531370295917799 : Int) * 5002919711718401005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G031082X - pinnedEdge 0) = N3.frac (10780831531370295917799) (5002919711718401005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082P00U = N3.frac (10780831531370295917799) (5002919711718401005000) := rfl
  have hInt9 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10780831531370295917799 : Int) * 5002919711718401005000 = (10780831531370295917799 : Int) * 5002919711718401005000 := rfl
  have hBridge12 : (q11EdgeS000G031082X - pinnedEdge 0) = q11EdgeS000G031082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082P00LogArgument_exact : q11EdgeS000G031082P00U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082P00LogArgument := by
  have hBridge1 : q11EdgeS000G031082P00U = N3.frac (10780831531370295917799) (5002919711718401005000) := rfl
  have hInt2 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10780831531370295917799 : Int) * (10780831531370295917799 : Int) * (25029205641900528618149519113985010025000000 : Int) = (116226328507787999773953205707276603765004401 : Int) * 5002919711718401005000 * 5002919711718401005000 := rfl
  have hBridge6 : (q11EdgeS000G031082P00U * q11EdgeS000G031082P00U) = N3.frac (116226328507787999773953205707276603765004401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00U ^ 2) = (q11EdgeS000G031082P00U * q11EdgeS000G031082P00U) := pow_two q11EdgeS000G031082P00U
  have hBridge8 : (q11EdgeS000G031082P00U ^ 2) = N3.frac (116226328507787999773953205707276603765004401) (25029205641900528618149519113985010025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116226328507787999773953205707276603765004401 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 25029205641900528618149519113985010025000000) * (25029205641900528618149519113985010025000000 : Int) = (116302884808900333325555705707276603765004401 : Int) * 25029205641900528618149519113985010025000000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082P00U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (116302884808900333325555705707276603765004401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082P00LogArgument = N3.frac (116302884808900333325555705707276603765004401) (25029205641900528618149519113985010025000000) := rfl
  have hInt23 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116302884808900333325555705707276603765004401 : Int) * 25029205641900528618149519113985010025000000 = (116302884808900333325555705707276603765004401 : Int) * 25029205641900528618149519113985010025000000 := rfl
  have hBridge26 : ((q11EdgeS000G031082P00U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082P00AtanArgument_exact : q11EdgeS000G031082P00U / q11EdgeS000G031082Y = q11EdgeS000G031082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G031082P00U = N3.frac (10780831531370295917799) (5002919711718401005000) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10780831531370295917799 : Int) * 1000583942343680201 * (276688093550000000000 : Int) = (10780831531370295917799 : Int) * 5002919711718401005000 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082P00U / q11EdgeS000G031082Y) = N3.frac (10780831531370295917799) (276688093550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082P00AtanArgument = N3.frac (10780831531370295917799) (276688093550000000000) := rfl
  have hInt10 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10780831531370295917799 : Int) * 276688093550000000000 = (10780831531370295917799 : Int) * 276688093550000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082P00U / q11EdgeS000G031082Y) = q11EdgeS000G031082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082P00LogK : Int := 2
def q11EdgeS000G031082P00LogDown : Rat := ((1277271600433 : Rat) / 1099511627776)
def q11EdgeS000G031082P00LogUp : Rat := ((638635800217 : Rat) / 549755813888)
def q11EdgeS000G031082P00LogY : Rat := ((177759972657 : Rat) / 2376783228209)
theorem q11EdgeS000G031082P00LogK_exact : logRed q11EdgeS000G031082P00LogArgument = q11EdgeS000G031082P00LogK := by
  have hBridge1 : q11EdgeS000G031082P00LogArgument = N3.frac (116302884808900333325555705707276603765004401) (25029205641900528618149519113985010025000000) := rfl
  have hInt2 : (25029205641900528618149519113985010025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4739984385270731137177927415700777354644399 : Int) * 116302884808900333325555705707276603765004401 + (22025223886181172984640457300695422770387601 : Int) * 25029205641900528618149519113985010025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082P00LogArgument.num = (116302884808900333325555705707276603765004401 : Int) ∧ q11EdgeS000G031082P00LogArgument.den = (25029205641900528618149519113985010025000000 : Nat) := N3.canonical hInt2 (-4739984385270731137177927415700777354644399) (22025223886181172984640457300695422770387601) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116302884808900333325555705707276603765004401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116302884808900333325555705707276603765004401 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116302884808900333325555705707276603765004401 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25029205641900528618149519113985010025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25029205641900528618149519113985010025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25029205641900528618149519113985010025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100116822567602114472598076455940040100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116302884808900333325555705707276603765004401 : Int) * 1 * (100116822567602114472598076455940040100000000 : Int) = (116302884808900333325555705707276603765004401 : Int) * 25029205641900528618149519113985010025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082P00LogArgument / pow2z (2 : Int)) = N3.frac (116302884808900333325555705707276603765004401) (100116822567602114472598076455940040100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100116822567602114472598076455940040100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100116822567602114472598076455940040099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116302884808900333325555705707276603765004401 : Int) * 3 ≤ (4 : Int) * 100116822567602114472598076455940040100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51558635843707457913725188701930349104986797 rfl
  have hBridge42 : (q11EdgeS000G031082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100116822567602114472598076455940040100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100116822567602114472598076455940040099999999 rfl
  have hInt45 : (2 : Int) * 100116822567602114472598076455940040100000000 ≤ (116302884808900333325555705707276603765004401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148675009291496771031470964209949731095013203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G031082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G031082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116302884808900333325555705707276603765004401 : Int) - (Nat.log2 25029205641900528618149519113985010025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G031082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G031082P00LogDown_exact : rdn (q11EdgeS000G031082P00LogArgument / pow2z q11EdgeS000G031082P00LogK) = q11EdgeS000G031082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G031082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P00LogArgument = N3.frac (116302884808900333325555705707276603765004401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100116822567602114472598076455940040100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116302884808900333325555705707276603765004401 : Int) * 1 * (100116822567602114472598076455940040100000000 : Int) = (116302884808900333325555705707276603765004401 : Int) * 25029205641900528618149519113985010025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P00LogArgument / pow2z q11EdgeS000G031082P00LogK) = N3.frac (116302884808900333325555705707276603765004401) (100116822567602114472598076455940040100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100116822567602114472598076455940040100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277271600433 : Int) * 100116822567602114472598076455940040100000000 ≤ (116302884808900333325555705707276603765004401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90783099760516483536280345527761764013842176 rfl
  have hInt18 : (116302884808900333325555705707276603765004401 : Int) * 1099511627776 < ((1277271600433 : Int)+1) * 100116822567602114472598076455940040100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9333722807085630936317730928178276086157823 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082P00LogArgument / pow2z q11EdgeS000G031082P00LogK)) = N3.frac (1277271600433) 1099511627776 := root129_rdn_cert (1277271600433 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P00LogDown = N3.frac (1277271600433) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277271600433 : Int) * 1099511627776 = (1277271600433 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082P00LogArgument / pow2z q11EdgeS000G031082P00LogK)) = q11EdgeS000G031082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P00LogUp_exact : rup (q11EdgeS000G031082P00LogArgument / pow2z q11EdgeS000G031082P00LogK) = q11EdgeS000G031082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G031082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P00LogArgument = N3.frac (116302884808900333325555705707276603765004401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100116822567602114472598076455940040100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116302884808900333325555705707276603765004401 : Int) * 1 * (100116822567602114472598076455940040100000000 : Int) = (116302884808900333325555705707276603765004401 : Int) * 25029205641900528618149519113985010025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P00LogArgument / pow2z q11EdgeS000G031082P00LogK) = N3.frac (116302884808900333325555705707276603765004401) (100116822567602114472598076455940040100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100116822567602114472598076455940040100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277271600434 : Int)-1) * 100116822567602114472598076455940040100000000 < (116302884808900333325555705707276603765004401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90783099760516483536280345527761764013842175 rfl
  have hInt18 : (116302884808900333325555705707276603765004401 : Int) * 1099511627776 ≤ (1277271600434 : Int) * 100116822567602114472598076455940040100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9333722807085630936317730928178276086157824 rfl
  have hBridge19 : (rup (q11EdgeS000G031082P00LogArgument / pow2z q11EdgeS000G031082P00LogK)) = N3.frac (1277271600434) 1099511627776 := root129_rup_cert (1277271600434 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P00LogUp = N3.frac (638635800217) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277271600434 : Int) * 549755813888 = (638635800217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082P00LogArgument / pow2z q11EdgeS000G031082P00LogK)) = q11EdgeS000G031082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P00LogY_exact : logCoordinate q11EdgeS000G031082P00LogDown = q11EdgeS000G031082P00LogY := by
  have hBridge1 : q11EdgeS000G031082P00LogDown = N3.frac (1277271600433) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1277271600433 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (177759972657 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082P00LogDown - (1 : Rat)) = N3.frac (177759972657) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1277271600433 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2376783228209 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082P00LogDown + (1 : Rat)) = N3.frac (2376783228209) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177759972657 : Int) * 1099511627776 * (2376783228209 : Int) = (177759972657 : Int) * 1099511627776 * (2376783228209 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082P00LogDown - (1 : Rat)) / (q11EdgeS000G031082P00LogDown + (1 : Rat))) = N3.frac (177759972657) (2376783228209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082P00LogDown = ((q11EdgeS000G031082P00LogDown - (1 : Rat)) / (q11EdgeS000G031082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082P00LogDown = N3.frac (177759972657) (2376783228209) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt23 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177759972657 : Int) * 2376783228209 = (177759972657 : Int) * 2376783228209 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082P00LogDown = q11EdgeS000G031082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082P00LogH0 : Rat := ((2219055644961957900852591223540298909059570053583582785272551404721061924305888481482477697035058298355529351143577748510808972 : Rat) / 2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385)
def q11EdgeS000G031082P00LogH1 : Rat := ((393403541407394417349098042616790546993366255305973652589990783921295296362524393059727711575370925089 : Rat) / 1176247132936002168819478858989846251731004585480123415738430417053184813644300142649964969926302954755)
def q11EdgeS000G031082P00LogH2 : Rat := ((13936940588424480787615985475639842946213845225617807787160990259840241217632 : Rat) / 69406185195902282529374828941797699720040054071204930925399012888476253562785)
def q11EdgeS000G031082P00LogH3 : Rat := ((352569641405078749175993368031486011808233590191735 : Rat) / 2457248179516701659816282956243802815153829921987597)
def q11EdgeS000G031082P00LogH4 : Rat := ((62424471123762705595581332 : Rat) / 559260752875663941961420419)
def q11EdgeS000G031082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P00LogP1 : Rat := ((31598607879017387639649 : Rat) / 5649098513895595373347681)
def q11EdgeS000G031082P00LogP2 : Rat := ((998472019891899729055420510718954563476843201 : Rat) / 31912314019697424153458220210958478118880908077761)
def q11EdgeS000G031082P00LogP3 : Rat := ((31550325834734588578490065290085018011112927929029920125135063676449 : Rat) / 180275805703642292284090464783890129142961179405727093312724708801237022241)
def q11EdgeS000G031082P00LogP4 : Rat := ((996946374507010208226522487152263927113600354962754893161108769123083179616331764339926401 : Rat) / 1018395786091776769540674336787745672494376264484955338301671356756004167657402720909060580022773121)
def q11EdgeS000G031082P00LogP5 : Rat := ((31502117564455032050709328972825210428350292701742496402245505639287244933975799193804591527712288507603769473249 : Rat) / 5753018121768592784600736982418605585447785858039892866623651069972055949588609425640498541892623588630944006319266914482401)
def q11EdgeS000G031082P00LogP6 : Rat := ((995423060277920813567132507647880150438124604009627395668165560947752793521416247192789585827214825432295121157424869468945920157249601 : Rat) / 32499366122097386842231869954289283758073435876018864243632409125683016238767866643531158625301023489452184014236731448453043106193227065624728662081)
theorem q11EdgeS000G031082P00LogH6_exact : hsum (q11EdgeS000G031082P00LogY ^ 2) 6 0 = q11EdgeS000G031082P00LogH6 := by
  have hBridge1 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt2 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge6 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge8 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082P00LogH5_exact : hsum (q11EdgeS000G031082P00LogY ^ 2) 5 1 = q11EdgeS000G031082P00LogH5 := by
  have hBridge1 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt2 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge6 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge8 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31598607879017387639649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5649098513895595373347681 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH6)) = q11EdgeS000G031082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P00LogY ^ 2) 5 0 q11EdgeS000G031082P00LogH6 q11EdgeS000G031082P00LogH5 q11EdgeS000G031082P00LogH6_exact hBridge32
theorem q11EdgeS000G031082P00LogH4_exact : hsum (q11EdgeS000G031082P00LogY ^ 2) 4 2 = q11EdgeS000G031082P00LogH4 := by
  have hBridge1 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt2 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge6 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge8 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P00LogH4 = N3.frac (62424471123762705595581332) (559260752875663941961420419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62140083652851549106824491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31598607879017387639649 : Int) * (1 : Int) * (62140083652851549106824491 : Int) = (31598607879017387639649 : Int) * 5649098513895595373347681 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH5) = N3.frac (31598607879017387639649) (62140083652851549106824491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62140083652851549106824491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559260752875663941961420419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62140083652851549106824491 + (31598607879017387639649 : Int) * 9) * (559260752875663941961420419 : Int) = (62424471123762705595581332 : Int) * 9 * 62140083652851549106824491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH5)) = N3.frac (62424471123762705595581332) (559260752875663941961420419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559260752875663941961420419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559260752875663941961420419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62424471123762705595581332 : Int) * 559260752875663941961420419 = (62424471123762705595581332 : Int) * 559260752875663941961420419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH5)) = q11EdgeS000G031082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P00LogY ^ 2) 4 1 q11EdgeS000G031082P00LogH5 q11EdgeS000G031082P00LogH4 q11EdgeS000G031082P00LogH5_exact hBridge32
theorem q11EdgeS000G031082P00LogH3_exact : hsum (q11EdgeS000G031082P00LogY ^ 2) 3 3 = q11EdgeS000G031082P00LogH3 := by
  have hBridge1 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt2 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge6 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge8 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P00LogH3 = N3.frac (352569641405078749175993368031486011808233590191735) (2457248179516701659816282956243802815153829921987597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P00LogH4 = N3.frac (62424471123762705595581332) (559260752875663941961420419) := rfl
  have hInt19 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559260752875663941961420419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (351035454216671665688040422320543259307689988855371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31598607879017387639649 : Int) * (62424471123762705595581332 : Int) * (351035454216671665688040422320543259307689988855371 : Int) = (219169598343869069707563672991821785791943048052 : Int) * 5649098513895595373347681 * 559260752875663941961420419 := rfl
  have hBridge23 : ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH4) = N3.frac (219169598343869069707563672991821785791943048052) (351035454216671665688040422320543259307689988855371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (351035454216671665688040422320543259307689988855371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2457248179516701659816282956243802815153829921987597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 351035454216671665688040422320543259307689988855371 + (219169598343869069707563672991821785791943048052 : Int) * 7) * (2457248179516701659816282956243802815153829921987597 : Int) = (352569641405078749175993368031486011808233590191735 : Int) * 7 * 351035454216671665688040422320543259307689988855371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH4)) = N3.frac (352569641405078749175993368031486011808233590191735) (2457248179516701659816282956243802815153829921987597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2457248179516701659816282956243802815153829921987597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2457248179516701659816282956243802815153829921987597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (352569641405078749175993368031486011808233590191735 : Int) * 2457248179516701659816282956243802815153829921987597 = (352569641405078749175993368031486011808233590191735 : Int) * 2457248179516701659816282956243802815153829921987597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH4)) = q11EdgeS000G031082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P00LogY ^ 2) 3 2 q11EdgeS000G031082P00LogH4 q11EdgeS000G031082P00LogH3 q11EdgeS000G031082P00LogH4_exact hBridge32
theorem q11EdgeS000G031082P00LogH2_exact : hsum (q11EdgeS000G031082P00LogY ^ 2) 2 4 = q11EdgeS000G031082P00LogH2 := by
  have hBridge1 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt2 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge6 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge8 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P00LogH2 = N3.frac (13936940588424480787615985475639842946213845225617807787160990259840241217632) (69406185195902282529374828941797699720040054071204930925399012888476253562785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P00LogH3 = N3.frac (352569641405078749175993368031486011808233590191735) (2457248179516701659816282956243802815153829921987597) := rfl
  have hInt19 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2457248179516701659816282956243802815153829921987597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13881237039180456505874965788359539944008010814240986185079802577695250712557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31598607879017387639649 : Int) * (352569641405078749175993368031486011808233590191735 : Int) * (13881237039180456505874965788359539944008010814240986185079802577695250712557 : Int) = (11140709848804856348203937456060600441166882275364320416237536428998101015 : Int) * 5649098513895595373347681 * 2457248179516701659816282956243802815153829921987597 := rfl
  have hBridge23 : ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH3) = N3.frac (11140709848804856348203937456060600441166882275364320416237536428998101015) (13881237039180456505874965788359539944008010814240986185079802577695250712557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13881237039180456505874965788359539944008010814240986185079802577695250712557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69406185195902282529374828941797699720040054071204930925399012888476253562785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13881237039180456505874965788359539944008010814240986185079802577695250712557 + (11140709848804856348203937456060600441166882275364320416237536428998101015 : Int) * 5) * (69406185195902282529374828941797699720040054071204930925399012888476253562785 : Int) = (13936940588424480787615985475639842946213845225617807787160990259840241217632 : Int) * 5 * 13881237039180456505874965788359539944008010814240986185079802577695250712557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH3)) = N3.frac (13936940588424480787615985475639842946213845225617807787160990259840241217632) (69406185195902282529374828941797699720040054071204930925399012888476253562785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69406185195902282529374828941797699720040054071204930925399012888476253562785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69406185195902282529374828941797699720040054071204930925399012888476253562785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13936940588424480787615985475639842946213845225617807787160990259840241217632 : Int) * 69406185195902282529374828941797699720040054071204930925399012888476253562785 = (13936940588424480787615985475639842946213845225617807787160990259840241217632 : Int) * 69406185195902282529374828941797699720040054071204930925399012888476253562785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH3)) = q11EdgeS000G031082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P00LogY ^ 2) 2 3 q11EdgeS000G031082P00LogH3 q11EdgeS000G031082P00LogH2 q11EdgeS000G031082P00LogH3_exact hBridge32
theorem q11EdgeS000G031082P00LogH1_exact : hsum (q11EdgeS000G031082P00LogY ^ 2) 1 5 = q11EdgeS000G031082P00LogH1 := by
  have hBridge1 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt2 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge6 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge8 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P00LogH1 = N3.frac (393403541407394417349098042616790546993366255305973652589990783921295296362524393059727711575370925089) (1176247132936002168819478858989846251731004585480123415738430417053184813644300142649964969926302954755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P00LogH2 = N3.frac (13936940588424480787615985475639842946213845225617807787160990259840241217632) (69406185195902282529374828941797699720040054071204930925399012888476253562785) := rfl
  have hInt19 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69406185195902282529374828941797699720040054071204930925399012888476253562785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (392082377645334056273159619663282083910334861826707805246143472351061604548100047549988323308767651585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31598607879017387639649 : Int) * (13936940588424480787615985475639842946213845225617807787160990259840241217632 : Int) * (392082377645334056273159619663282083910334861826707805246143472351061604548100047549988323308767651585 : Int) = (440387920686787025312807651169487694343797826421949114615770523411230604808115169913129422201091168 : Int) * 5649098513895595373347681 * 69406185195902282529374828941797699720040054071204930925399012888476253562785 := rfl
  have hBridge23 : ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH2) = N3.frac (440387920686787025312807651169487694343797826421949114615770523411230604808115169913129422201091168) (392082377645334056273159619663282083910334861826707805246143472351061604548100047549988323308767651585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (392082377645334056273159619663282083910334861826707805246143472351061604548100047549988323308767651585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1176247132936002168819478858989846251731004585480123415738430417053184813644300142649964969926302954755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 392082377645334056273159619663282083910334861826707805246143472351061604548100047549988323308767651585 + (440387920686787025312807651169487694343797826421949114615770523411230604808115169913129422201091168 : Int) * 3) * (1176247132936002168819478858989846251731004585480123415738430417053184813644300142649964969926302954755 : Int) = (393403541407394417349098042616790546993366255305973652589990783921295296362524393059727711575370925089 : Int) * 3 * 392082377645334056273159619663282083910334861826707805246143472351061604548100047549988323308767651585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH2)) = N3.frac (393403541407394417349098042616790546993366255305973652589990783921295296362524393059727711575370925089) (1176247132936002168819478858989846251731004585480123415738430417053184813644300142649964969926302954755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1176247132936002168819478858989846251731004585480123415738430417053184813644300142649964969926302954755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1176247132936002168819478858989846251731004585480123415738430417053184813644300142649964969926302954755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (393403541407394417349098042616790546993366255305973652589990783921295296362524393059727711575370925089 : Int) * 1176247132936002168819478858989846251731004585480123415738430417053184813644300142649964969926302954755 = (393403541407394417349098042616790546993366255305973652589990783921295296362524393059727711575370925089 : Int) * 1176247132936002168819478858989846251731004585480123415738430417053184813644300142649964969926302954755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH2)) = q11EdgeS000G031082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P00LogY ^ 2) 1 4 q11EdgeS000G031082P00LogH2 q11EdgeS000G031082P00LogH1 q11EdgeS000G031082P00LogH2_exact hBridge32
theorem q11EdgeS000G031082P00LogH0_exact : hsum (q11EdgeS000G031082P00LogY ^ 2) 0 6 = q11EdgeS000G031082P00LogH0 := by
  have hBridge1 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt2 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge6 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge8 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P00LogH0 = N3.frac (2219055644961957900852591223540298909059570053583582785272551404721061924305888481482477697035058298355529351143577748510808972) (2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P00LogH1 = N3.frac (393403541407394417349098042616790546993366255305973652589990783921295296362524393059727711575370925089) (1176247132936002168819478858989846251731004585480123415738430417053184813644300142649964969926302954755) := rfl
  have hInt19 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1176247132936002168819478858989846251731004585480123415738430417053184813644300142649964969926302954755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31598607879017387639649 : Int) * (393403541407394417349098042616790546993366255305973652589990783921295296362524393059727711575370925089 : Int) * (2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385 : Int) = (4143668081049678781307485309135758662172498238224031622445742781820383714273852610885758406398216732615908710659986435084587 : Int) * 5649098513895595373347681 * 1176247132936002168819478858989846251731004585480123415738430417053184813644300142649964969926302954755 := rfl
  have hBridge23 : ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH1) = N3.frac (4143668081049678781307485309135758662172498238224031622445742781820383714273852610885758406398216732615908710659986435084587) (2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385 + (4143668081049678781307485309135758662172498238224031622445742781820383714273852610885758406398216732615908710659986435084587 : Int) * 1) * (2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385 : Int) = (2219055644961957900852591223540298909059570053583582785272551404721061924305888481482477697035058298355529351143577748510808972 : Int) * 1 * 2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH1)) = N3.frac (2219055644961957900852591223540298909059570053583582785272551404721061924305888481482477697035058298355529351143577748510808972) (2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2219055644961957900852591223540298909059570053583582785272551404721061924305888481482477697035058298355529351143577748510808972 : Int) * 2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385 = (2219055644961957900852591223540298909059570053583582785272551404721061924305888481482477697035058298355529351143577748510808972 : Int) * 2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P00LogY ^ 2) * q11EdgeS000G031082P00LogH1)) = q11EdgeS000G031082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P00LogY ^ 2) 0 5 q11EdgeS000G031082P00LogH1 q11EdgeS000G031082P00LogH0 q11EdgeS000G031082P00LogH1_exact hBridge32
theorem q11EdgeS000G031082P00LogP0_exact : (q11EdgeS000G031082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P00LogP0 := by
  have hBridge1 : q11EdgeS000G031082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082P00LogP1_exact : (q11EdgeS000G031082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P00LogP1 := by
  have hBridge1 : q11EdgeS000G031082P00LogP1 = N3.frac (31598607879017387639649) (5649098513895595373347681) := rfl
  have hBridge2 : q11EdgeS000G031082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt4 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge8 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge10 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31598607879017387639649 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 1 * 5649098513895595373347681 := rfl
  have hBridge15 : (q11EdgeS000G031082P00LogP0 * (q11EdgeS000G031082P00LogY ^ 2)) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31598607879017387639649 : Int) * 5649098513895595373347681 = (31598607879017387639649 : Int) * 5649098513895595373347681 := rfl
  have hBridge19 : (q11EdgeS000G031082P00LogP0 * (q11EdgeS000G031082P00LogY ^ 2)) = q11EdgeS000G031082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P00LogY ^ 2) 0 q11EdgeS000G031082P00LogP0 q11EdgeS000G031082P00LogP1 q11EdgeS000G031082P00LogP0_exact hBridge19
theorem q11EdgeS000G031082P00LogP2_exact : (q11EdgeS000G031082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P00LogP2 := by
  have hBridge1 : q11EdgeS000G031082P00LogP2 = N3.frac (998472019891899729055420510718954563476843201) (31912314019697424153458220210958478118880908077761) := rfl
  have hBridge2 : q11EdgeS000G031082P00LogP1 = N3.frac (31598607879017387639649) (5649098513895595373347681) := rfl
  have hBridge3 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt4 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge8 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge10 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge9.trans hBridge8
  have hInt11 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31912314019697424153458220210958478118880908077761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31598607879017387639649 : Int) * (31598607879017387639649 : Int) * (31912314019697424153458220210958478118880908077761 : Int) = (998472019891899729055420510718954563476843201 : Int) * 5649098513895595373347681 * 5649098513895595373347681 := rfl
  have hBridge15 : (q11EdgeS000G031082P00LogP1 * (q11EdgeS000G031082P00LogY ^ 2)) = N3.frac (998472019891899729055420510718954563476843201) (31912314019697424153458220210958478118880908077761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31912314019697424153458220210958478118880908077761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31912314019697424153458220210958478118880908077761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (998472019891899729055420510718954563476843201 : Int) * 31912314019697424153458220210958478118880908077761 = (998472019891899729055420510718954563476843201 : Int) * 31912314019697424153458220210958478118880908077761 := rfl
  have hBridge19 : (q11EdgeS000G031082P00LogP1 * (q11EdgeS000G031082P00LogY ^ 2)) = q11EdgeS000G031082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P00LogY ^ 2) 1 q11EdgeS000G031082P00LogP1 q11EdgeS000G031082P00LogP2 q11EdgeS000G031082P00LogP1_exact hBridge19
theorem q11EdgeS000G031082P00LogP3_exact : (q11EdgeS000G031082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P00LogP3 := by
  have hBridge1 : q11EdgeS000G031082P00LogP3 = N3.frac (31550325834734588578490065290085018011112927929029920125135063676449) (180275805703642292284090464783890129142961179405727093312724708801237022241) := rfl
  have hBridge2 : q11EdgeS000G031082P00LogP2 = N3.frac (998472019891899729055420510718954563476843201) (31912314019697424153458220210958478118880908077761) := rfl
  have hBridge3 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt4 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge8 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge10 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge9.trans hBridge8
  have hInt11 : (31912314019697424153458220210958478118880908077761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180275805703642292284090464783890129142961179405727093312724708801237022241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (998472019891899729055420510718954563476843201 : Int) * (31598607879017387639649 : Int) * (180275805703642292284090464783890129142961179405727093312724708801237022241 : Int) = (31550325834734588578490065290085018011112927929029920125135063676449 : Int) * 31912314019697424153458220210958478118880908077761 * 5649098513895595373347681 := rfl
  have hBridge15 : (q11EdgeS000G031082P00LogP2 * (q11EdgeS000G031082P00LogY ^ 2)) = N3.frac (31550325834734588578490065290085018011112927929029920125135063676449) (180275805703642292284090464783890129142961179405727093312724708801237022241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180275805703642292284090464783890129142961179405727093312724708801237022241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180275805703642292284090464783890129142961179405727093312724708801237022241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31550325834734588578490065290085018011112927929029920125135063676449 : Int) * 180275805703642292284090464783890129142961179405727093312724708801237022241 = (31550325834734588578490065290085018011112927929029920125135063676449 : Int) * 180275805703642292284090464783890129142961179405727093312724708801237022241 := rfl
  have hBridge19 : (q11EdgeS000G031082P00LogP2 * (q11EdgeS000G031082P00LogY ^ 2)) = q11EdgeS000G031082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P00LogY ^ 2) 2 q11EdgeS000G031082P00LogP2 q11EdgeS000G031082P00LogP3 q11EdgeS000G031082P00LogP2_exact hBridge19
theorem q11EdgeS000G031082P00LogP4_exact : (q11EdgeS000G031082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P00LogP4 := by
  have hBridge1 : q11EdgeS000G031082P00LogP4 = N3.frac (996946374507010208226522487152263927113600354962754893161108769123083179616331764339926401) (1018395786091776769540674336787745672494376264484955338301671356756004167657402720909060580022773121) := rfl
  have hBridge2 : q11EdgeS000G031082P00LogP3 = N3.frac (31550325834734588578490065290085018011112927929029920125135063676449) (180275805703642292284090464783890129142961179405727093312724708801237022241) := rfl
  have hBridge3 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt4 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge8 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge10 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge9.trans hBridge8
  have hInt11 : (180275805703642292284090464783890129142961179405727093312724708801237022241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1018395786091776769540674336787745672494376264484955338301671356756004167657402720909060580022773121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31550325834734588578490065290085018011112927929029920125135063676449 : Int) * (31598607879017387639649 : Int) * (1018395786091776769540674336787745672494376264484955338301671356756004167657402720909060580022773121 : Int) = (996946374507010208226522487152263927113600354962754893161108769123083179616331764339926401 : Int) * 180275805703642292284090464783890129142961179405727093312724708801237022241 * 5649098513895595373347681 := rfl
  have hBridge15 : (q11EdgeS000G031082P00LogP3 * (q11EdgeS000G031082P00LogY ^ 2)) = N3.frac (996946374507010208226522487152263927113600354962754893161108769123083179616331764339926401) (1018395786091776769540674336787745672494376264484955338301671356756004167657402720909060580022773121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1018395786091776769540674336787745672494376264484955338301671356756004167657402720909060580022773121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1018395786091776769540674336787745672494376264484955338301671356756004167657402720909060580022773121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (996946374507010208226522487152263927113600354962754893161108769123083179616331764339926401 : Int) * 1018395786091776769540674336787745672494376264484955338301671356756004167657402720909060580022773121 = (996946374507010208226522487152263927113600354962754893161108769123083179616331764339926401 : Int) * 1018395786091776769540674336787745672494376264484955338301671356756004167657402720909060580022773121 := rfl
  have hBridge19 : (q11EdgeS000G031082P00LogP3 * (q11EdgeS000G031082P00LogY ^ 2)) = q11EdgeS000G031082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P00LogY ^ 2) 3 q11EdgeS000G031082P00LogP3 q11EdgeS000G031082P00LogP4 q11EdgeS000G031082P00LogP3_exact hBridge19
theorem q11EdgeS000G031082P00LogP5_exact : (q11EdgeS000G031082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P00LogP5 := by
  have hBridge1 : q11EdgeS000G031082P00LogP5 = N3.frac (31502117564455032050709328972825210428350292701742496402245505639287244933975799193804591527712288507603769473249) (5753018121768592784600736982418605585447785858039892866623651069972055949588609425640498541892623588630944006319266914482401) := rfl
  have hBridge2 : q11EdgeS000G031082P00LogP4 = N3.frac (996946374507010208226522487152263927113600354962754893161108769123083179616331764339926401) (1018395786091776769540674336787745672494376264484955338301671356756004167657402720909060580022773121) := rfl
  have hBridge3 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt4 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge8 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge10 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge9.trans hBridge8
  have hInt11 : (1018395786091776769540674336787745672494376264484955338301671356756004167657402720909060580022773121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5753018121768592784600736982418605585447785858039892866623651069972055949588609425640498541892623588630944006319266914482401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (996946374507010208226522487152263927113600354962754893161108769123083179616331764339926401 : Int) * (31598607879017387639649 : Int) * (5753018121768592784600736982418605585447785858039892866623651069972055949588609425640498541892623588630944006319266914482401 : Int) = (31502117564455032050709328972825210428350292701742496402245505639287244933975799193804591527712288507603769473249 : Int) * 1018395786091776769540674336787745672494376264484955338301671356756004167657402720909060580022773121 * 5649098513895595373347681 := rfl
  have hBridge15 : (q11EdgeS000G031082P00LogP4 * (q11EdgeS000G031082P00LogY ^ 2)) = N3.frac (31502117564455032050709328972825210428350292701742496402245505639287244933975799193804591527712288507603769473249) (5753018121768592784600736982418605585447785858039892866623651069972055949588609425640498541892623588630944006319266914482401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5753018121768592784600736982418605585447785858039892866623651069972055949588609425640498541892623588630944006319266914482401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5753018121768592784600736982418605585447785858039892866623651069972055949588609425640498541892623588630944006319266914482401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31502117564455032050709328972825210428350292701742496402245505639287244933975799193804591527712288507603769473249 : Int) * 5753018121768592784600736982418605585447785858039892866623651069972055949588609425640498541892623588630944006319266914482401 = (31502117564455032050709328972825210428350292701742496402245505639287244933975799193804591527712288507603769473249 : Int) * 5753018121768592784600736982418605585447785858039892866623651069972055949588609425640498541892623588630944006319266914482401 := rfl
  have hBridge19 : (q11EdgeS000G031082P00LogP4 * (q11EdgeS000G031082P00LogY ^ 2)) = q11EdgeS000G031082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P00LogY ^ 2) 4 q11EdgeS000G031082P00LogP4 q11EdgeS000G031082P00LogP5 q11EdgeS000G031082P00LogP4_exact hBridge19
theorem q11EdgeS000G031082P00LogP6_exact : (q11EdgeS000G031082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P00LogP6 := by
  have hBridge1 : q11EdgeS000G031082P00LogP6 = N3.frac (995423060277920813567132507647880150438124604009627395668165560947752793521416247192789585827214825432295121157424869468945920157249601) (32499366122097386842231869954289283758073435876018864243632409125683016238767866643531158625301023489452184014236731448453043106193227065624728662081) := rfl
  have hBridge2 : q11EdgeS000G031082P00LogP5 = N3.frac (31502117564455032050709328972825210428350292701742496402245505639287244933975799193804591527712288507603769473249) (5753018121768592784600736982418605585447785858039892866623651069972055949588609425640498541892623588630944006319266914482401) := rfl
  have hBridge3 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hInt4 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge8 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge10 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge9.trans hBridge8
  have hInt11 : (5753018121768592784600736982418605585447785858039892866623651069972055949588609425640498541892623588630944006319266914482401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32499366122097386842231869954289283758073435876018864243632409125683016238767866643531158625301023489452184014236731448453043106193227065624728662081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31502117564455032050709328972825210428350292701742496402245505639287244933975799193804591527712288507603769473249 : Int) * (31598607879017387639649 : Int) * (32499366122097386842231869954289283758073435876018864243632409125683016238767866643531158625301023489452184014236731448453043106193227065624728662081 : Int) = (995423060277920813567132507647880150438124604009627395668165560947752793521416247192789585827214825432295121157424869468945920157249601 : Int) * 5753018121768592784600736982418605585447785858039892866623651069972055949588609425640498541892623588630944006319266914482401 * 5649098513895595373347681 := rfl
  have hBridge15 : (q11EdgeS000G031082P00LogP5 * (q11EdgeS000G031082P00LogY ^ 2)) = N3.frac (995423060277920813567132507647880150438124604009627395668165560947752793521416247192789585827214825432295121157424869468945920157249601) (32499366122097386842231869954289283758073435876018864243632409125683016238767866643531158625301023489452184014236731448453043106193227065624728662081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32499366122097386842231869954289283758073435876018864243632409125683016238767866643531158625301023489452184014236731448453043106193227065624728662081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32499366122097386842231869954289283758073435876018864243632409125683016238767866643531158625301023489452184014236731448453043106193227065624728662081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (995423060277920813567132507647880150438124604009627395668165560947752793521416247192789585827214825432295121157424869468945920157249601 : Int) * 32499366122097386842231869954289283758073435876018864243632409125683016238767866643531158625301023489452184014236731448453043106193227065624728662081 = (995423060277920813567132507647880150438124604009627395668165560947752793521416247192789585827214825432295121157424869468945920157249601 : Int) * 32499366122097386842231869954289283758073435876018864243632409125683016238767866643531158625301023489452184014236731448453043106193227065624728662081 := rfl
  have hBridge19 : (q11EdgeS000G031082P00LogP5 * (q11EdgeS000G031082P00LogY ^ 2)) = q11EdgeS000G031082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P00LogY ^ 2) 5 q11EdgeS000G031082P00LogP5 q11EdgeS000G031082P00LogP6 q11EdgeS000G031082P00LogP5_exact hBridge19
def q11EdgeS000G031082P00LogPositive : QI := ⟨((1689019729761 : Rat) / 1099511627776), ((1689019729763 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P00LogPositive_exact : logPos q11EdgeS000G031082P00LogArgument q11EdgeS000G031082P00LogK = q11EdgeS000G031082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082P00LogArgument q11EdgeS000G031082P00LogK q11EdgeS000G031082P00LogDown q11EdgeS000G031082P00LogUp q11EdgeS000G031082P00LogY q11EdgeS000G031082P00LogH0 q11EdgeS000G031082P00LogP6 q11EdgeS000G031082P00LogPositive
    q11EdgeS000G031082P00LogDown_exact q11EdgeS000G031082P00LogUp_exact q11EdgeS000G031082P00LogY_exact q11EdgeS000G031082P00LogH0_exact q11EdgeS000G031082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P00LogDown = N3.frac (1277271600433) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P00LogUp = N3.frac (638635800217) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G031082P00LogY = N3.frac (177759972657) (2376783228209) := rfl
  have hBridge7 : q11EdgeS000G031082P00LogH0 = N3.frac (2219055644961957900852591223540298909059570053583582785272551404721061924305888481482477697035058298355529351143577748510808972) (2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385) := rfl
  have hBridge8 : q11EdgeS000G031082P00LogP6 = N3.frac (995423060277920813567132507647880150438124604009627395668165560947752793521416247192789585827214825432295121157424869468945920157249601) (32499366122097386842231869954289283758073435876018864243632409125683016238767866643531158625301023489452184014236731448453043106193227065624728662081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1277271600433 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277271600432 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2376783228209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2376783228208 rfl
  have hInt15 : (0 : Int) * 2376783228209 ≤ (177759972657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177759972657 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G031082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177759972657 : Int) * (2219055644961957900852591223540298909059570053583582785272551404721061924305888481482477697035058298355529351143577748510808972 : Int) * (5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465 : Int) = (394459270772799136260741732884121708812036102309193700774144639995842908376618540172416486249564293086079845524043332256435025331670278604 : Int) * 2376783228209 * 2214911976880908222071283738231163150397397555345358753650105661939241540591614628871591938628660081622913442432917762075724385 := rfl
  have hBridge21 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogH0) = N3.frac (394459270772799136260741732884121708812036102309193700774144639995842908376618540172416486249564293086079845524043332256435025331670278604) (5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (394459270772799136260741732884121708812036102309193700774144639995842908376618540172416486249564293086079845524043332256435025331670278604 : Int) * (5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465 : Int) = (788918541545598272521483465768243417624072204618387401548289279991685816753237080344832972499128586172159691048086664512870050663340557208 : Int) * 1 * 5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogH0)) = N3.frac (788918541545598272521483465768243417624072204618387401548289279991685816753237080344832972499128586172159691048086664512870050663340557208) (5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32499366122097386842231869954289283758073435876018864243632409125683016238767866643531158625301023489452184014236731448453043106193227065624728662081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77243948326424836748762944444458357116768212287892472043962358434076710548022859217587996644521021233651899782303082987198816273087771025966894882800568667842929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177759972657 : Int) * (995423060277920813567132507647880150438124604009627395668165560947752793521416247192789585827214825432295121157424869468945920157249601 : Int) * (77243948326424836748762944444458357116768212287892472043962358434076710548022859217587996644521021233651899782303082987198816273087771025966894882800568667842929 : Int) = (176946375977150466640504669193383018925894076179110318418731230359421603581962318844905829784200062095309808941698346989331620877764394214084159857 : Int) * 2376783228209 * 32499366122097386842231869954289283758073435876018864243632409125683016238767866643531158625301023489452184014236731448453043106193227065624728662081 := rfl
  have hBridge31 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogP6) = N3.frac (176946375977150466640504669193383018925894076179110318418731230359421603581962318844905829784200062095309808941698346989331620877764394214084159857) (77243948326424836748762944444458357116768212287892472043962358434076710548022859217587996644521021233651899782303082987198816273087771025966894882800568667842929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2376783228209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (177759972657 : Int) * (177759972657 : Int) * (5649098513895595373347681 : Int) = (31598607879017387639649 : Int) * 2376783228209 * 2376783228209 := rfl
  have hBridge36 : (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) = N3.frac (31598607879017387639649) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G031082P00LogY ^ 2) = (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogY) := pow_two q11EdgeS000G031082P00LogY
  have hBridge38 : (q11EdgeS000G031082P00LogY ^ 2) = N3.frac (31598607879017387639649) (5649098513895595373347681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5649098513895595373347681 - (31598607879017387639649 : Int) * 1) * (5649098513895595373347681 : Int) = (5617499906016577985708032 : Int) * 1 * 5649098513895595373347681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G031082P00LogY ^ 2)) = N3.frac (5617499906016577985708032) (5649098513895595373347681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77243948326424836748762944444458357116768212287892472043962358434076710548022859217587996644521021233651899782303082987198816273087771025966894882800568667842929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5649098513895595373347681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76811879169161970537862001564823265316326973047286285959350576138402041267810526579885924075432419111639563618133539355879100322162494388984108695156766841765888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5617499906016577985708032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (176946375977150466640504669193383018925894076179110318418731230359421603581962318844905829784200062095309808941698346989331620877764394214084159857 : Int) * 5649098513895595373347681 * (76811879169161970537862001564823265316326973047286285959350576138402041267810526579885924075432419111639563618133539355879100322162494388984108695156766841765888 : Int) = (176946375977150466640504669193383018925894076179110318418731230359421603581962318844905829784200062095309808941698346989331620877764394214084159857 : Int) * 77243948326424836748762944444458357116768212287892472043962358434076710548022859217587996644521021233651899782303082987198816273087771025966894882800568667842929 * (5617499906016577985708032 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogP6) / ((1 : Rat) - (q11EdgeS000G031082P00LogY ^ 2))) = N3.frac (176946375977150466640504669193383018925894076179110318418731230359421603581962318844905829784200062095309808941698346989331620877764394214084159857) (76811879169161970537862001564823265316326973047286285959350576138402041267810526579885924075432419111639563618133539355879100322162494388984108695156766841765888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76811879169161970537862001564823265316326973047286285959350576138402041267810526579885924075432419111639563618133539355879100322162494388984108695156766841765888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38405939584580985268931000782411632658163486523643142979675288069201020633905263289942962037716209555819781809066769677939550161081247194492054347578383420882944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (176946375977150466640504669193383018925894076179110318418731230359421603581962318844905829784200062095309808941698346989331620877764394214084159857 : Int) * (38405939584580985268931000782411632658163486523643142979675288069201020633905263289942962037716209555819781809066769677939550161081247194492054347578383420882944 : Int) = (176946375977150466640504669193383018925894076179110318418731230359421603581962318844905829784200062095309808941698346989331620877764394214084159857 : Int) * 1 * 76811879169161970537862001564823265316326973047286285959350576138402041267810526579885924075432419111639563618133539355879100322162494388984108695156766841765888 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogP6) / ((1 : Rat) - (q11EdgeS000G031082P00LogY ^ 2)))) = N3.frac (176946375977150466640504669193383018925894076179110318418731230359421603581962318844905829784200062095309808941698346989331620877764394214084159857) (38405939584580985268931000782411632658163486523643142979675288069201020633905263289942962037716209555819781809066769677939550161081247194492054347578383420882944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G031082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G031082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G031082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G031082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((638635800217 : Int) * 1099511627776 - (1277271600433 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G031082P00LogUp - q11EdgeS000G031082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277271600433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1277271600433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1277271600433 : Int) = (1 : Int) * 1099511627776 * (1277271600433 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G031082P00LogUp - q11EdgeS000G031082P00LogDown) / q11EdgeS000G031082P00LogDown) = N3.frac (1) (1277271600433) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38405939584580985268931000782411632658163486523643142979675288069201020633905263289942962037716209555819781809066769677939550161081247194492054347578383420882944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((788918541545598272521483465768243417624072204618387401548289279991685816753237080344832972499128586172159691048086664512870050663340557208 : Int) * 38405939584580985268931000782411632658163486523643142979675288069201020633905263289942962037716209555819781809066769677939550161081247194492054347578383420882944 - (176946375977150466640504669193383018925894076179110318418731230359421603581962318844905829784200062095309808941698346989331620877764394214084159857 : Int) * 5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465) * (14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440 : Int) = (2215874916493498911100118861929924264428125190972486291872364509058171459248933546241988382420436616365697437815469386364231161519751160834537125691503681239002383 : Int) * 5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465 * 38405939584580985268931000782411632658163486523643142979675288069201020633905263289942962037716209555819781809066769677939550161081247194492054347578383420882944 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogP6) / ((1 : Rat) - (q11EdgeS000G031082P00LogY ^ 2))))) = N3.frac (2215874916493498911100118861929924264428125190972486291872364509058171459248933546241988382420436616365697437815469386364231161519751160834537125691503681239002383) (14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G031082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1410130189901702816823810129282806260432523947868596081464289274849166197209694515860370672657083576106130218171187050438568764878871933925575344449775468544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2215874916493498911100118861929924264428125190972486291872364509058171459248933546241988382420436616365697437815469386364231161519751160834537125691503681239002383 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440) * (1410130189901702816823810129282806260432523947868596081464289274849166197209694515860370672657083576106130218171187050438568764878871933925575344449775468544000000000000000000000 : Int) = (2166177830328520528096048460679217060885471272595775491136464197972906898018752162138407875869444125632346580522456517153979734691632502181428904062476117457182468603416435567071 : Int) * 14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogP6) / ((1 : Rat) - (q11EdgeS000G031082P00LogY ^ 2))))) + ((q11EdgeS000G031082P00LogK : Rat) * L2.lo)) = N3.frac (2166177830328520528096048460679217060885471272595775491136464197972906898018752162138407875869444125632346580522456517153979734691632502181428904062476117457182468603416435567071) (1410130189901702816823810129282806260432523947868596081464289274849166197209694515860370672657083576106130218171187050438568764878871933925575344449775468544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38405939584580985268931000782411632658163486523643142979675288069201020633905263289942962037716209555819781809066769677939550161081247194492054347578383420882944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((788918541545598272521483465768243417624072204618387401548289279991685816753237080344832972499128586172159691048086664512870050663340557208 : Int) * 38405939584580985268931000782411632658163486523643142979675288069201020633905263289942962037716209555819781809066769677939550161081247194492054347578383420882944 + (176946375977150466640504669193383018925894076179110318418731230359421603581962318844905829784200062095309808941698346989331620877764394214084159857 : Int) * 5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465) * (14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440 : Int) = (2215874916493635159809621267789237453023404095897059230311022424003353882296310300876746493405947193854631271863282774917116269246932946182613004275048526042092273 : Int) * 5264365638609783018794436427869869264086489142826106522385734897237899332064332329325091742826767317287841647529491361473355996492441176465 * 38405939584580985268931000782411632658163486523643142979675288069201020633905263289942962037716209555819781809066769677939550161081247194492054347578383420882944 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogP6) / ((1 : Rat) - (q11EdgeS000G031082P00LogY ^ 2))))) = N3.frac (2215874916493635159809621267789237453023404095897059230311022424003353882296310300876746493405947193854631271863282774917116269246932946182613004275048526042092273) (14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277271600433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2215874916493635159809621267789237453023404095897059230311022424003353882296310300876746493405947193854631271863282774917116269246932946182613004275048526042092273 : Int) * 1277271600433 + (1 : Int) * 14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440) * (14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440 : Int) = (2215874916505211622274653036350583121019283597430779324101177790674027302215958402438580247785480900497903263272513077787934022638570746313326873363878447265075953 : Int) * 14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440 * 1277271600433 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogP6) / ((1 : Rat) - (q11EdgeS000G031082P00LogY ^ 2))))) + ((q11EdgeS000G031082P00LogUp - q11EdgeS000G031082P00LogDown) / q11EdgeS000G031082P00LogDown)) = N3.frac (2215874916505211622274653036350583121019283597430779324101177790674027302215958402438580247785480900497903263272513077787934022638570746313326873363878447265075953) (14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G031082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1410130189901702816823810129282806260432523947868596081464289274849166197209694515860370672657083576106130218171187050438568764878871933925575344449775468544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2215874916505211622274653036350583121019283597430779324101177790674027302215958402438580247785480900497903263272513077787934022638570746313326873363878447265075953 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440) * (1410130189901702816823810129282806260432523947868596081464289274849166197209694515860370672657083576106130218171187050438568764878871933925575344449775468544000000000000000000000 : Int) = (2166177830329637539281132493491410570487849667396033172923535346486611299326942968337469903920167328992471350327037698945445884318536131306146921764236154532781419165668037285409 : Int) * 14786286740063679328538435301228478573392942311602610047174985906642392944053526366628040384520740678990615996490706326006726812016280169879440923817677617039933440 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogP6) / ((1 : Rat) - (q11EdgeS000G031082P00LogY ^ 2))))) + ((q11EdgeS000G031082P00LogUp - q11EdgeS000G031082P00LogDown) / q11EdgeS000G031082P00LogDown)) + ((q11EdgeS000G031082P00LogK : Rat) * L2.hi)) = N3.frac (2166177830329637539281132493491410570487849667396033172923535346486611299326942968337469903920167328992471350327037698945445884318536131306146921764236154532781419165668037285409) (1410130189901702816823810129282806260432523947868596081464289274849166197209694515860370672657083576106130218171187050438568764878871933925575344449775468544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1410130189901702816823810129282806260432523947868596081464289274849166197209694515860370672657083576106130218171187050438568764878871933925575344449775468544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689019729761 : Int) * 1410130189901702816823810129282806260432523947868596081464289274849166197209694515860370672657083576106130218171187050438568764878871933925575344449775468544000000000000000000000 ≤ (2166177830328520528096048460679217060885471272595775491136464197972906898018752162138407875869444125632346580522456517153979734691632502181428904062476117457182468603416435567071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1193843859233116163165178447954433436490325667222198284667838539802755737273318665673968297134896317859298129817833139985648142788049014344601989157229898808418465142056834564096 rfl
  have hInt114 : (2166177830328520528096048460679217060885471272595775491136464197972906898018752162138407875869444125632346580522456517153979734691632502181428904062476117457182468603416435567071 : Int) * 1099511627776 < ((1689019729761 : Int)+1) * 1410130189901702816823810129282806260432523947868596081464289274849166197209694515860370672657083576106130218171187050438568764878871933925575344449775468544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216286330668586653658631681328372823942198280646397796796450735046410459936375850186402375522187258246832088353353910452920622090822919580973355292545569735581534857943165435903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogP6) / ((1 : Rat) - (q11EdgeS000G031082P00LogY ^ 2))))) + ((q11EdgeS000G031082P00LogK : Rat) * L2.lo))) = N3.frac (1689019729761) 1099511627776 := root129_rdn_cert (1689019729761 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1410130189901702816823810129282806260432523947868596081464289274849166197209694515860370672657083576106130218171187050438568764878871933925575344449775468544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689019729763 : Int)-1) * 1410130189901702816823810129282806260432523947868596081464289274849166197209694515860370672657083576106130218171187050438568764878871933925575344449775468544000000000000000000000 < (2166177830329637539281132493491410570487849667396033172923535346486611299326942968337469903920167328992471350327037698945445884318536131306146921764236154532781419165668037285409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1011880455687157075022848962684982563983099805304429337032518591018006705592066096256039244981671120045516525119364051427063719509686840677187509845367333123027490135109883920383 rfl
  have hInt118 : (2166177830329637539281132493491410570487849667396033172923535346486611299326942968337469903920167328992471350327037698945445884318536131306146921764236154532781419165668037285409 : Int) * 1099511627776 ≤ (1689019729763 : Int) * 1410130189901702816823810129282806260432523947868596081464289274849166197209694515860370672657083576106130218171187050438568764878871933925575344449775468544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398249734214545741800961166597823696449424142564166744431770683831159491617628419604331427675412456060613693051822999011505045369185093248387834604408135420972509864890116079616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogP6) / ((1 : Rat) - (q11EdgeS000G031082P00LogY ^ 2))))) + ((q11EdgeS000G031082P00LogUp - q11EdgeS000G031082P00LogDown) / q11EdgeS000G031082P00LogDown)) + ((q11EdgeS000G031082P00LogK : Rat) * L2.hi))) = N3.frac (1689019729763) 1099511627776 := root129_rup_cert (1689019729763 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G031082P00LogPositive.lo = N3.frac (1689019729761) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G031082P00LogPositive.hi = N3.frac (1689019729763) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689019729761 : Int) * 1099511627776 = (1689019729761 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogP6) / ((1 : Rat) - (q11EdgeS000G031082P00LogY ^ 2))))) + ((q11EdgeS000G031082P00LogK : Rat) * L2.lo))) = q11EdgeS000G031082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689019729763 : Int) * 1099511627776 = (1689019729763 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P00LogY * q11EdgeS000G031082P00LogP6) / ((1 : Rat) - (q11EdgeS000G031082P00LogY ^ 2))))) + ((q11EdgeS000G031082P00LogUp - q11EdgeS000G031082P00LogDown) / q11EdgeS000G031082P00LogDown)) + ((q11EdgeS000G031082P00LogK : Rat) * L2.hi))) = q11EdgeS000G031082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G031082P00LogValue : QI := ⟨((1689019729761 : Rat) / 1099511627776), ((1689019729763 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P00LogValue_exact : logI q11EdgeS000G031082P00LogArgument = q11EdgeS000G031082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082P00LogArgument q11EdgeS000G031082P00LogK q11EdgeS000G031082P00LogPositive q11EdgeS000G031082P00LogValue q11EdgeS000G031082P00LogK_exact q11EdgeS000G031082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P00LogArgument = N3.frac (116302884808900333325555705707276603765004401) (25029205641900528618149519113985010025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt7 : (0 : Int) * 25029205641900528618149519113985010025000000 < (116302884808900333325555705707276603765004401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116302884808900333325555705707276603765004400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P00LogPositive.lo = N3.frac (1689019729761) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G031082P00LogPositive.hi = N3.frac (1689019729763) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G031082P00LogValue.lo = N3.frac (1689019729761) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G031082P00LogValue.hi = N3.frac (1689019729763) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689019729761 : Int) * 1099511627776 = (1689019729761 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G031082P00LogPositive.lo = q11EdgeS000G031082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1689019729763 : Int) * 1099511627776 = (1689019729763 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G031082P00LogPositive.hi = q11EdgeS000G031082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082P00AtanMagnitude : Rat := ((10780831531370295917799 : Rat) / 276688093550000000000)
def q11EdgeS000G031082P00AtanReduced : Rat := ((276688093550000000000 : Rat) / 10780831531370295917799)
def q11EdgeS000G031082P00AtanRatio : Rat := ((276688093550000000000 : Rat) / 10780831531370295917799)
def q11EdgeS000G031082P00AtanDown : Rat := ((28218767285 : Rat) / 1099511627776)
def q11EdgeS000G031082P00AtanUp : Rat := ((14109383643 : Rat) / 549755813888)
def q11EdgeS000G031082P00AtanIndex : Nat := 0
theorem q11EdgeS000G031082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082P00AtanArgument = q11EdgeS000G031082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082P00AtanArgument = N3.frac (10780831531370295917799) (276688093550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (0 : Int) * 276688093550000000000 ≤ (10780831531370295917799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10780831531370295917799 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082P00AtanMagnitude = N3.frac (10780831531370295917799) (276688093550000000000) := rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10780831531370295917799 : Int) * 276688093550000000000 = (10780831531370295917799 : Int) * 276688093550000000000 := rfl
  have hBridge11 : q11EdgeS000G031082P00AtanArgument = q11EdgeS000G031082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082P00AtanMagnitude = q11EdgeS000G031082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G031082P00AtanMagnitude = N3.frac (10780831531370295917799) (276688093550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (1 : Int) * 276688093550000000000 < (10780831531370295917799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10504143437820295917798 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10780831531370295917799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10780831531370295917799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 276688093550000000000 * (10780831531370295917799 : Int) = (276688093550000000000 : Int) * 1 * (10780831531370295917799 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082P00AtanMagnitude) = N3.frac (276688093550000000000) (10780831531370295917799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082P00AtanReduced = N3.frac (276688093550000000000) (10780831531370295917799) := rfl
  have hInt14 : (10780831531370295917799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10780831531370295917799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (276688093550000000000 : Int) * 10780831531370295917799 = (276688093550000000000 : Int) * 10780831531370295917799 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082P00AtanMagnitude) = q11EdgeS000G031082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082P00AtanIndex_exact : atIdx q11EdgeS000G031082P00AtanReduced = q11EdgeS000G031082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G031082P00AtanReduced = N3.frac (276688093550000000000) (10780831531370295917799) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (10780831531370295917799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10780831531370295917798 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (276688093550000000000 : Int) * 8 < (1 : Int) * 10780831531370295917799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8567326782970295917798 rfl
  have hBridge13 : q11EdgeS000G031082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082P00AtanIndex]
theorem q11EdgeS000G031082P00AtanRatio_exact : (q11EdgeS000G031082P00AtanReduced - (q11EdgeS000G031082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082P00AtanReduced * ((q11EdgeS000G031082P00AtanIndex : Rat) / 4)) = q11EdgeS000G031082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G031082P00AtanReduced = N3.frac (276688093550000000000) (10780831531370295917799) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10780831531370295917799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10780831531370295917799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((276688093550000000000 : Int) * 1 - (0 : Int) * 10780831531370295917799) * (10780831531370295917799 : Int) = (276688093550000000000 : Int) * 10780831531370295917799 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082P00AtanReduced - ((q11EdgeS000G031082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (276688093550000000000) (10780831531370295917799) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10780831531370295917799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276688093550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 10780831531370295917799 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082P00AtanReduced * ((q11EdgeS000G031082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082P00AtanReduced * ((q11EdgeS000G031082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10780831531370295917799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10780831531370295917799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (276688093550000000000 : Int) * 1 * (10780831531370295917799 : Int) = (276688093550000000000 : Int) * 10780831531370295917799 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P00AtanReduced - ((q11EdgeS000G031082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P00AtanReduced * ((q11EdgeS000G031082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (276688093550000000000) (10780831531370295917799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082P00AtanRatio = N3.frac (276688093550000000000) (10780831531370295917799) := rfl
  have hInt35 : (10780831531370295917799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (10780831531370295917799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (276688093550000000000 : Int) * 10780831531370295917799 = (276688093550000000000 : Int) * 10780831531370295917799 := rfl
  have hBridge38 : ((q11EdgeS000G031082P00AtanReduced - ((q11EdgeS000G031082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P00AtanReduced * ((q11EdgeS000G031082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082P00AtanDown_exact : rdn q11EdgeS000G031082P00AtanRatio = q11EdgeS000G031082P00AtanDown := by
  have hBridge1 : q11EdgeS000G031082P00AtanRatio = N3.frac (276688093550000000000) (10780831531370295917799) := rfl
  have hInt2 : 0 < (10780831531370295917799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28218767285 : Int) * 10780831531370295917799 ≤ (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2870108778844529594285 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 < ((28218767285 : Int)+1) * 10780831531370295917799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7910722752525766323513 rfl
  have hBridge5 : (rdn q11EdgeS000G031082P00AtanRatio) = N3.frac (28218767285) 1099511627776 := root129_rdn_cert (28218767285 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28218767285 : Int) * 1099511627776 = (28218767285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082P00AtanRatio) = q11EdgeS000G031082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082P00AtanUp_exact : rup q11EdgeS000G031082P00AtanRatio = q11EdgeS000G031082P00AtanUp := by
  have hBridge1 : q11EdgeS000G031082P00AtanRatio = N3.frac (276688093550000000000) (10780831531370295917799) := rfl
  have hInt2 : 0 < (10780831531370295917799 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28218767286 : Int)-1) * 10780831531370295917799 < (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2870108778844529594284 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 ≤ (28218767286 : Int) * 10780831531370295917799 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7910722752525766323514 rfl
  have hBridge5 : (rup q11EdgeS000G031082P00AtanRatio) = N3.frac (28218767286) 1099511627776 := root129_rup_cert (28218767286 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P00AtanUp = N3.frac (14109383643) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28218767286 : Int) * 549755813888 = (14109383643 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082P00AtanRatio) = q11EdgeS000G031082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082P00AtanH0 : Rat := ((1789106416523398699065375726770124121732459517555590827006218791518845787937996242968640767872139144246440158413455197357593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G031082P00AtanH1 : Rat := ((493218095355849116868370474224942092348874042408688589888674547835510540060863324943090984177858271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G031082P00AtanH2 : Rat := ((1223849233802212346440234357701266840340765373589707407664352281527257210893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G031082P00AtanH3 : Rat := ((144614576745205400831019256043407913558173059702799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G031082P00AtanH4 : Rat := ((13291017326317156045326911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G031082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P00AtanP1 : Rat := ((796298827084986271225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G031082P00AtanP2 : Rat := ((634091822016924865182365372446729263000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G031082P00AtanP3 : Rat := ((504926574136259143859335490297583694743778062776390473594515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G031082P00AtanP4 : Rat := ((402072438748743521201467293630351556285495340780804426741606663136081580578750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G031082P00AtanP5 : Rat := ((320169811378824450988175953117502953152200189232299789695820066235388730856715155471271670044230947265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G031082P00AtanP6 : Rat := ((254950845268979201388701368350417435583799953426189707034720760003901776668099194748793583870001678270753763952730078369140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G031082P00AtanH6_exact : hsum (-q11EdgeS000G031082P00AtanDown ^ 2) 6 0 = q11EdgeS000G031082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28218767285 : Int) * (28218767285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00AtanDown ^ 2) = (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) := pow_two q11EdgeS000G031082P00AtanDown
  have hBridge8 : (q11EdgeS000G031082P00AtanDown ^ 2) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P00AtanDown ^ 2)) = N3.frac (-796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082P00AtanH5_exact : hsum (-q11EdgeS000G031082P00AtanDown ^ 2) 5 1 = q11EdgeS000G031082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28218767285 : Int) * (28218767285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00AtanDown ^ 2) = (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) := pow_two q11EdgeS000G031082P00AtanDown
  have hBridge8 : (q11EdgeS000G031082P00AtanDown ^ 2) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P00AtanDown ^ 2)) = N3.frac (-796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-796298827084986271225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH6)) = q11EdgeS000G031082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P00AtanDown ^ 2) 5 0 q11EdgeS000G031082P00AtanH6 q11EdgeS000G031082P00AtanH5 q11EdgeS000G031082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_43a79499ce14ce2c : q11EdgeS000G031082P00AtanH4 = N3.frac (13291017326317156045326911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanH4_exact : hsum (-q11EdgeS000G031082P00AtanDown ^ 2) 4 2 = q11EdgeS000G031082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28218767285 : Int) * (28218767285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00AtanDown ^ 2) = (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) := pow_two q11EdgeS000G031082P00AtanDown
  have hBridge8 : (q11EdgeS000G031082P00AtanDown ^ 2) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P00AtanDown ^ 2)) = N3.frac (-796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P00AtanH4 = N3.frac (13291017326317156045326911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43a79499ce14ce2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-796298827084986271225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-796298827084986271225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH5) = N3.frac (-796298827084986271225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-796298827084986271225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291017326317156045326911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH5)) = N3.frac (13291017326317156045326911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291017326317156045326911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291017326317156045326911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH5)) = q11EdgeS000G031082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P00AtanDown ^ 2) 4 1 q11EdgeS000G031082P00AtanH5 q11EdgeS000G031082P00AtanH4 q11EdgeS000G031082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1a8b9be8cf14b5d6 : q11EdgeS000G031082P00AtanH3 = N3.frac (144614576745205400831019256043407913558173059702799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanH3_exact : hsum (-q11EdgeS000G031082P00AtanDown ^ 2) 3 3 = q11EdgeS000G031082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28218767285 : Int) * (28218767285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00AtanDown ^ 2) = (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) := pow_two q11EdgeS000G031082P00AtanDown
  have hBridge8 : (q11EdgeS000G031082P00AtanDown ^ 2) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P00AtanDown ^ 2)) = N3.frac (-796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P00AtanH3 = N3.frac (144614576745205400831019256043407913558173059702799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a8b9be8cf14b5d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P00AtanH4 = N3.frac (13291017326317156045326911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43a79499ce14ce2c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-796298827084986271225 : Int) * (13291017326317156045326911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-10583621507712581592220342214872198252037435975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH4) = N3.frac (-10583621507712581592220342214872198252037435975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-10583621507712581592220342214872198252037435975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144614576745205400831019256043407913558173059702799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH4)) = N3.frac (144614576745205400831019256043407913558173059702799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144614576745205400831019256043407913558173059702799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144614576745205400831019256043407913558173059702799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH4)) = q11EdgeS000G031082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P00AtanDown ^ 2) 3 2 q11EdgeS000G031082P00AtanH4 q11EdgeS000G031082P00AtanH3 q11EdgeS000G031082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e9258a7afd26f988 : q11EdgeS000G031082P00AtanH2 = N3.frac (1223849233802212346440234357701266840340765373589707407664352281527257210893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanH2_exact : hsum (-q11EdgeS000G031082P00AtanDown ^ 2) 2 4 = q11EdgeS000G031082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28218767285 : Int) * (28218767285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00AtanDown ^ 2) = (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) := pow_two q11EdgeS000G031082P00AtanDown
  have hBridge8 : (q11EdgeS000G031082P00AtanDown ^ 2) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P00AtanDown ^ 2)) = N3.frac (-796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P00AtanH2 = N3.frac (1223849233802212346440234357701266840340765373589707407664352281527257210893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e9258a7afd26f988
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P00AtanH3 = N3.frac (144614576745205400831019256043407913558173059702799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a8b9be8cf14b5d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-796298827084986271225 : Int) * (144614576745205400831019256043407913558173059702799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-115156417841598792198162062715138225536193389019306062784163193705658775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH3) = N3.frac (-115156417841598792198162062715138225536193389019306062784163193705658775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-115156417841598792198162062715138225536193389019306062784163193705658775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223849233802212346440234357701266840340765373589707407664352281527257210893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH3)) = N3.frac (1223849233802212346440234357701266840340765373589707407664352281527257210893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223849233802212346440234357701266840340765373589707407664352281527257210893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223849233802212346440234357701266840340765373589707407664352281527257210893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH3)) = q11EdgeS000G031082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P00AtanDown ^ 2) 2 3 q11EdgeS000G031082P00AtanH3 q11EdgeS000G031082P00AtanH2 q11EdgeS000G031082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5b174472cf013341 : q11EdgeS000G031082P00AtanH1 = N3.frac (493218095355849116868370474224942092348874042408688589888674547835510540060863324943090984177858271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanH1_exact : hsum (-q11EdgeS000G031082P00AtanDown ^ 2) 1 5 = q11EdgeS000G031082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28218767285 : Int) * (28218767285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00AtanDown ^ 2) = (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) := pow_two q11EdgeS000G031082P00AtanDown
  have hBridge8 : (q11EdgeS000G031082P00AtanDown ^ 2) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P00AtanDown ^ 2)) = N3.frac (-796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P00AtanH1 = N3.frac (493218095355849116868370474224942092348874042408688589888674547835510540060863324943090984177858271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b174472cf013341
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P00AtanH2 = N3.frac (1223849233802212346440234357701266840340765373589707407664352281527257210893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e9258a7afd26f988
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-796298827084986271225 : Int) * (1223849233802212346440234357701266840340765373589707407664352281527257210893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-194909941881112164879539900224446124350702255698199969092063571422216594464642112213257904490785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH2) = N3.frac (-194909941881112164879539900224446124350702255698199969092063571422216594464642112213257904490785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-194909941881112164879539900224446124350702255698199969092063571422216594464642112213257904490785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493218095355849116868370474224942092348874042408688589888674547835510540060863324943090984177858271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH2)) = N3.frac (493218095355849116868370474224942092348874042408688589888674547835510540060863324943090984177858271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493218095355849116868370474224942092348874042408688589888674547835510540060863324943090984177858271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493218095355849116868370474224942092348874042408688589888674547835510540060863324943090984177858271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH2)) = q11EdgeS000G031082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P00AtanDown ^ 2) 1 4 q11EdgeS000G031082P00AtanH2 q11EdgeS000G031082P00AtanH1 q11EdgeS000G031082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_47e0fe79d8176dbe : q11EdgeS000G031082P00AtanH0 = N3.frac (1789106416523398699065375726770124121732459517555590827006218791518845787937996242968640767872139144246440158413455197357593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanH0_exact : hsum (-q11EdgeS000G031082P00AtanDown ^ 2) 0 6 = q11EdgeS000G031082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (28218767285 : Int) * (28218767285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P00AtanDown ^ 2) = (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) := pow_two q11EdgeS000G031082P00AtanDown
  have hBridge8 : (q11EdgeS000G031082P00AtanDown ^ 2) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P00AtanDown ^ 2)) = N3.frac (-796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P00AtanH0 = N3.frac (1789106416523398699065375726770124121732459517555590827006218791518845787937996242968640767872139144246440158413455197357593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47e0fe79d8176dbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P00AtanH1 = N3.frac (493218095355849116868370474224942092348874042408688589888674547835510540060863324943090984177858271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b174472cf013341
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-796298827084986271225 : Int) * (493218095355849116868370474224942092348874042408688589888674547835510540060863324943090984177858271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-392748990828953566176259427963107178026596875061067385428142563823014119674704909703461950996372938640739763658815551975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH1) = N3.frac (-392748990828953566176259427963107178026596875061067385428142563823014119674704909703461950996372938640739763658815551975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-392748990828953566176259427963107178026596875061067385428142563823014119674704909703461950996372938640739763658815551975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789106416523398699065375726770124121732459517555590827006218791518845787937996242968640767872139144246440158413455197357593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH1)) = N3.frac (1789106416523398699065375726770124121732459517555590827006218791518845787937996242968640767872139144246440158413455197357593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789106416523398699065375726770124121732459517555590827006218791518845787937996242968640767872139144246440158413455197357593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789106416523398699065375726770124121732459517555590827006218791518845787937996242968640767872139144246440158413455197357593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P00AtanDown ^ 2)) * q11EdgeS000G031082P00AtanH1)) = q11EdgeS000G031082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P00AtanDown ^ 2) 0 5 q11EdgeS000G031082P00AtanH1 q11EdgeS000G031082P00AtanH0 q11EdgeS000G031082P00AtanH1_exact hBridge33
theorem q11EdgeS000G031082P00AtanP0_exact : (q11EdgeS000G031082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G031082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_65755248bf7177ff : q11EdgeS000G031082P00AtanP1 = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanP1_exact : (q11EdgeS000G031082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G031082P00AtanP1 = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_65755248bf7177ff
  have hBridge2 : q11EdgeS000G031082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28218767285 : Int) * (28218767285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P00AtanDown ^ 2) = (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) := pow_two q11EdgeS000G031082P00AtanDown
  have hBridge10 : (q11EdgeS000G031082P00AtanDown ^ 2) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (796298827084986271225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P00AtanP0 * (q11EdgeS000G031082P00AtanDown ^ 2)) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (796298827084986271225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (796298827084986271225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P00AtanP0 * (q11EdgeS000G031082P00AtanDown ^ 2)) = q11EdgeS000G031082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P00AtanDown ^ 2) 0 q11EdgeS000G031082P00AtanP0 q11EdgeS000G031082P00AtanP1 q11EdgeS000G031082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0a2751807c573931 : q11EdgeS000G031082P00AtanP2 = N3.frac (634091822016924865182365372446729263000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanP2_exact : (q11EdgeS000G031082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G031082P00AtanP2 = N3.frac (634091822016924865182365372446729263000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a2751807c573931
  have hBridge2 : q11EdgeS000G031082P00AtanP1 = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_65755248bf7177ff
  have hBridge3 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28218767285 : Int) * (28218767285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P00AtanDown ^ 2) = (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) := pow_two q11EdgeS000G031082P00AtanDown
  have hBridge10 : (q11EdgeS000G031082P00AtanDown ^ 2) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (796298827084986271225 : Int) * (796298827084986271225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (634091822016924865182365372446729263000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P00AtanP1 * (q11EdgeS000G031082P00AtanDown ^ 2)) = N3.frac (634091822016924865182365372446729263000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (634091822016924865182365372446729263000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (634091822016924865182365372446729263000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P00AtanP1 * (q11EdgeS000G031082P00AtanDown ^ 2)) = q11EdgeS000G031082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P00AtanDown ^ 2) 1 q11EdgeS000G031082P00AtanP1 q11EdgeS000G031082P00AtanP2 q11EdgeS000G031082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f571273d6ded5ba0 : q11EdgeS000G031082P00AtanP3 = N3.frac (504926574136259143859335490297583694743778062776390473594515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanP3_exact : (q11EdgeS000G031082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G031082P00AtanP3 = N3.frac (504926574136259143859335490297583694743778062776390473594515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f571273d6ded5ba0
  have hBridge2 : q11EdgeS000G031082P00AtanP2 = N3.frac (634091822016924865182365372446729263000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a2751807c573931
  have hBridge3 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28218767285 : Int) * (28218767285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P00AtanDown ^ 2) = (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) := pow_two q11EdgeS000G031082P00AtanDown
  have hBridge10 : (q11EdgeS000G031082P00AtanDown ^ 2) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (634091822016924865182365372446729263000625 : Int) * (796298827084986271225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (504926574136259143859335490297583694743778062776390473594515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P00AtanP2 * (q11EdgeS000G031082P00AtanDown ^ 2)) = N3.frac (504926574136259143859335490297583694743778062776390473594515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (504926574136259143859335490297583694743778062776390473594515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (504926574136259143859335490297583694743778062776390473594515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P00AtanP2 * (q11EdgeS000G031082P00AtanDown ^ 2)) = q11EdgeS000G031082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P00AtanDown ^ 2) 2 q11EdgeS000G031082P00AtanP2 q11EdgeS000G031082P00AtanP3 q11EdgeS000G031082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4a8a188b45543226 : q11EdgeS000G031082P00AtanP4 = N3.frac (402072438748743521201467293630351556285495340780804426741606663136081580578750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanP4_exact : (q11EdgeS000G031082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G031082P00AtanP4 = N3.frac (402072438748743521201467293630351556285495340780804426741606663136081580578750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a8a188b45543226
  have hBridge2 : q11EdgeS000G031082P00AtanP3 = N3.frac (504926574136259143859335490297583694743778062776390473594515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f571273d6ded5ba0
  have hBridge3 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28218767285 : Int) * (28218767285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P00AtanDown ^ 2) = (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) := pow_two q11EdgeS000G031082P00AtanDown
  have hBridge10 : (q11EdgeS000G031082P00AtanDown ^ 2) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (504926574136259143859335490297583694743778062776390473594515625 : Int) * (796298827084986271225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (402072438748743521201467293630351556285495340780804426741606663136081580578750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P00AtanP3 * (q11EdgeS000G031082P00AtanDown ^ 2)) = N3.frac (402072438748743521201467293630351556285495340780804426741606663136081580578750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (402072438748743521201467293630351556285495340780804426741606663136081580578750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (402072438748743521201467293630351556285495340780804426741606663136081580578750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P00AtanP3 * (q11EdgeS000G031082P00AtanDown ^ 2)) = q11EdgeS000G031082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P00AtanDown ^ 2) 3 q11EdgeS000G031082P00AtanP3 q11EdgeS000G031082P00AtanP4 q11EdgeS000G031082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dbd62d991a1bf68e : q11EdgeS000G031082P00AtanP5 = N3.frac (320169811378824450988175953117502953152200189232299789695820066235388730856715155471271670044230947265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanP5_exact : (q11EdgeS000G031082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G031082P00AtanP5 = N3.frac (320169811378824450988175953117502953152200189232299789695820066235388730856715155471271670044230947265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbd62d991a1bf68e
  have hBridge2 : q11EdgeS000G031082P00AtanP4 = N3.frac (402072438748743521201467293630351556285495340780804426741606663136081580578750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a8a188b45543226
  have hBridge3 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28218767285 : Int) * (28218767285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P00AtanDown ^ 2) = (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) := pow_two q11EdgeS000G031082P00AtanDown
  have hBridge10 : (q11EdgeS000G031082P00AtanDown ^ 2) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (402072438748743521201467293630351556285495340780804426741606663136081580578750390625 : Int) * (796298827084986271225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (320169811378824450988175953117502953152200189232299789695820066235388730856715155471271670044230947265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P00AtanP4 * (q11EdgeS000G031082P00AtanDown ^ 2)) = N3.frac (320169811378824450988175953117502953152200189232299789695820066235388730856715155471271670044230947265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (320169811378824450988175953117502953152200189232299789695820066235388730856715155471271670044230947265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (320169811378824450988175953117502953152200189232299789695820066235388730856715155471271670044230947265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P00AtanP4 * (q11EdgeS000G031082P00AtanDown ^ 2)) = q11EdgeS000G031082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P00AtanDown ^ 2) 4 q11EdgeS000G031082P00AtanP4 q11EdgeS000G031082P00AtanP5 q11EdgeS000G031082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8211733bc225c04d : q11EdgeS000G031082P00AtanP6 = N3.frac (254950845268979201388701368350417435583799953426189707034720760003901776668099194748793583870001678270753763952730078369140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanP6_exact : (q11EdgeS000G031082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G031082P00AtanP6 = N3.frac (254950845268979201388701368350417435583799953426189707034720760003901776668099194748793583870001678270753763952730078369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8211733bc225c04d
  have hBridge2 : q11EdgeS000G031082P00AtanP5 = N3.frac (320169811378824450988175953117502953152200189232299789695820066235388730856715155471271670044230947265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dbd62d991a1bf68e
  have hBridge3 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (28218767285 : Int) * (28218767285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (796298827084986271225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P00AtanDown ^ 2) = (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanDown) := pow_two q11EdgeS000G031082P00AtanDown
  have hBridge10 : (q11EdgeS000G031082P00AtanDown ^ 2) = N3.frac (796298827084986271225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (320169811378824450988175953117502953152200189232299789695820066235388730856715155471271670044230947265625 : Int) * (796298827084986271225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (254950845268979201388701368350417435583799953426189707034720760003901776668099194748793583870001678270753763952730078369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P00AtanP5 * (q11EdgeS000G031082P00AtanDown ^ 2)) = N3.frac (254950845268979201388701368350417435583799953426189707034720760003901776668099194748793583870001678270753763952730078369140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (254950845268979201388701368350417435583799953426189707034720760003901776668099194748793583870001678270753763952730078369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (254950845268979201388701368350417435583799953426189707034720760003901776668099194748793583870001678270753763952730078369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P00AtanP5 * (q11EdgeS000G031082P00AtanDown ^ 2)) = q11EdgeS000G031082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P00AtanDown ^ 2) 5 q11EdgeS000G031082P00AtanP5 q11EdgeS000G031082P00AtanP6 q11EdgeS000G031082P00AtanP5_exact hBridge19
def q11EdgeS000G031082P00AtanSeries : QI := ⟨((793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815 : Rat) / (9009 * 2 ^ 520)), ((793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G031082P00AtanShifted : QI := ⟨((793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815 : Rat) / (9009 * 2 ^ 520)), ((793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G031082P00AtanPositive : QI := ⟨((4556605716113311549095969883029818202680410886411930358939717057749744919911565091647628651184690332363346815443391044293847656624635921243340212543858495775961750639544436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4556605716115993646803182389870835634878495495735049723679539518119042141706219735968790337372402200806479933073520713388942331785663478256204798050829456234440935605840312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G031082P00AtanValue : QI := ⟨((1698896252185 : Rat) / 1099511627776), ((1698896252187 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c5055500db435fa3 : q11EdgeS000G031082P00AtanSeries.lo = N3.frac (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b76955e45389f49 : q11EdgeS000G031082P00AtanSeries.hi = N3.frac (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanSeries_exact : atser q11EdgeS000G031082P00AtanRatio = q11EdgeS000G031082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082P00AtanRatio q11EdgeS000G031082P00AtanDown q11EdgeS000G031082P00AtanUp q11EdgeS000G031082P00AtanH0 q11EdgeS000G031082P00AtanP6 q11EdgeS000G031082P00AtanSeries
    q11EdgeS000G031082P00AtanDown_exact q11EdgeS000G031082P00AtanUp_exact q11EdgeS000G031082P00AtanH0_exact q11EdgeS000G031082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P00AtanDown = N3.frac (28218767285) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P00AtanUp = N3.frac (14109383643) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G031082P00AtanH0 = N3.frac (1789106416523398699065375726770124121732459517555590827006218791518845787937996242968640767872139144246440158413455197357593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47e0fe79d8176dbe
  have hBridge7 : q11EdgeS000G031082P00AtanP6 = N3.frac (254950845268979201388701368350417435583799953426189707034720760003901776668099194748793583870001678270753763952730078369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8211733bc225c04d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (28218767285 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28218767285 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (28218767285 : Int) * (1789106416523398699065375726770124121732459517555590827006218791518845787937996242968640767872139144246440158413455197357593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (50486377615974066646197584634813877281733286156584589597969181325664240981624775989536391381347599146629341519947827027007663794745005 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanH0) = N3.frac (50486377615974066646197584634813877281733286156584589597969181325664240981624775989536391381347599146629341519947827027007663794745005) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (28218767285 : Int) * (254950845268979201388701368350417435583799953426189707034720760003901776668099194748793583870001678270753763952730078369140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (7194398571759367313492912741841493947345729001727485767075112541508439927795133859912100177728707051681841686519911821918591622314453125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanP6) = N3.frac (7194398571759367313492912741841493947345729001727485767075112541508439927795133859912100177728707051681841686519911821918591622314453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7194398571759367313492912741841493947345729001727485767075112541508439927795133859912100177728707051681841686519911821918591622314453125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (7194398571759367313492912741841493947345729001727485767075112541508439927795133859912100177728707051681841686519911821918591622314453125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanP6) / (13 : Rat)) = N3.frac (7194398571759367313492912741841493947345729001727485767075112541508439927795133859912100177728707051681841686519911821918591622314453125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((50486377615974066646197584634813877281733286156584589597969181325664240981624775989536391381347599146629341519947827027007663794745005 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (7194398571759367313492912741841493947345729001727485767075112541508439927795133859912100177728707051681841686519911821918591622314453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanH0) - ((q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanP6) / (13 : Rat))) = N3.frac (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((50486377615974066646197584634813877281733286156584589597969181325664240981624775989536391381347599146629341519947827027007663794745005 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (7194398571759367313492912741841493947345729001727485767075112541508439927795133859912100177728707051681841686519911821918591622314453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (793445710703946515948317169173912778365121993051715643504482221378076973671597690781377306512671821780200776323178655211472263465800634997736714366282258477065 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanH0) + ((q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanP6) / (13 : Rat))) = N3.frac (793445710703946515948317169173912778365121993051715643504482221378076973671597690781377306512671821780200776323178655211472263465800634997736714366282258477065) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14109383643 : Int) * 1099511627776 - (28218767285 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G031082P00AtanUp - q11EdgeS000G031082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((793445710703946515948317169173912778365121993051715643504482221378076973671597690781377306512671821780200776323178655211472263465800634997736714366282258477065 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanH0) + ((q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P00AtanUp - q11EdgeS000G031082P00AtanDown)) = N3.frac (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082P00AtanSeries.lo = N3.frac (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5055500db435fa3
  have hBridge52 : q11EdgeS000G031082P00AtanSeries.hi = N3.frac (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b76955e45389f49
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanH0) - ((q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanP6) / (13 : Rat))) = q11EdgeS000G031082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanH0) + ((q11EdgeS000G031082P00AtanDown * q11EdgeS000G031082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P00AtanUp - q11EdgeS000G031082P00AtanDown)) = q11EdgeS000G031082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_15ba2c35da2a51cc : q11EdgeS000G031082P00AtanShifted.lo = N3.frac (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7a502a20fd992cd : q11EdgeS000G031082P00AtanShifted.hi = N3.frac (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanShifted_exact : atanS q11EdgeS000G031082P00AtanReduced = q11EdgeS000G031082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082P00AtanReduced q11EdgeS000G031082P00AtanRatio q11EdgeS000G031082P00AtanIndex q11EdgeS000G031082P00AtanSeries q11EdgeS000G031082P00AtanShifted
    q11EdgeS000G031082P00AtanIndex_exact q11EdgeS000G031082P00AtanRatio_exact q11EdgeS000G031082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P00AtanSeries.lo = N3.frac (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5055500db435fa3
  have hBridge5 : q11EdgeS000G031082P00AtanSeries.hi = N3.frac (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b76955e45389f49
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082P00AtanSeries.lo) = N3.frac (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082P00AtanSeries.hi) = N3.frac (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082P00AtanShifted.lo = N3.frac (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15ba2c35da2a51cc
  have hBridge17 : q11EdgeS000G031082P00AtanShifted.hi = N3.frac (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7a502a20fd992cd
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082P00AtanSeries.lo) = q11EdgeS000G031082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082P00AtanSeries.hi) = q11EdgeS000G031082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f3b5451ffd25f975 : q11EdgeS000G031082P00AtanPositive.lo = N3.frac (4556605716113311549095969883029818202680410886411930358939717057749744919911565091647628651184690332363346815443391044293847656624635921243340212543858495775961750639544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8358e5693474f53e : q11EdgeS000G031082P00AtanPositive.hi = N3.frac (4556605716115993646803182389870835634878495495735049723679539518119042141706219735968790337372402200806479933073520713388942331785663478256204798050829456234440935605840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P00AtanPositive_exact : atanP q11EdgeS000G031082P00AtanMagnitude = q11EdgeS000G031082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082P00AtanMagnitude q11EdgeS000G031082P00AtanReduced q11EdgeS000G031082P00AtanShifted q11EdgeS000G031082P00AtanPositive
    q11EdgeS000G031082P00AtanReduced_exact q11EdgeS000G031082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P00AtanMagnitude = N3.frac (10780831531370295917799) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (1 : Int) * 276688093550000000000 < (10780831531370295917799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10504143437820295917798 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082P00AtanShifted.lo = N3.frac (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15ba2c35da2a51cc
  have hBridge24 : q11EdgeS000G031082P00AtanShifted.hi = N3.frac (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7a502a20fd992cd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (793445710732070348638113943186429587808328628300204764171750946476167118720862664776404574984335659462699775491357536033945015731465725810631422528606626672649 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4556605716113311549095969883029818202680410886411930358939717057749744919911565091647628651184690332363346815443391044293847656624635921243340212543858495775961750639544436807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P00AtanShifted.hi) = N3.frac (4556605716113311549095969883029818202680410886411930358939717057749744919911565091647628651184690332363346815443391044293847656624635921243340212543858495775961750639544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (793445710703946515938345732753454295268620815991523332893461040981682678398431584798846608772747766250362605476846667237841230888284037212557546377754426445815 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4556605716115993646803182389870835634878495495735049723679539518119042141706219735968790337372402200806479933073520713388942331785663478256204798050829456234440935605840312249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P00AtanShifted.lo) = N3.frac (4556605716115993646803182389870835634878495495735049723679539518119042141706219735968790337372402200806479933073520713388942331785663478256204798050829456234440935605840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082P00AtanPositive.lo = N3.frac (4556605716113311549095969883029818202680410886411930358939717057749744919911565091647628651184690332363346815443391044293847656624635921243340212543858495775961750639544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3b5451ffd25f975
  have hBridge46 : q11EdgeS000G031082P00AtanPositive.hi = N3.frac (4556605716115993646803182389870835634878495495735049723679539518119042141706219735968790337372402200806479933073520713388942331785663478256204798050829456234440935605840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8358e5693474f53e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4556605716113311549095969883029818202680410886411930358939717057749744919911565091647628651184690332363346815443391044293847656624635921243340212543858495775961750639544436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4556605716113311549095969883029818202680410886411930358939717057749744919911565091647628651184690332363346815443391044293847656624635921243340212543858495775961750639544436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P00AtanShifted.hi) = q11EdgeS000G031082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4556605716115993646803182389870835634878495495735049723679539518119042141706219735968790337372402200806479933073520713388942331785663478256204798050829456234440935605840312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4556605716115993646803182389870835634878495495735049723679539518119042141706219735968790337372402200806479933073520713388942331785663478256204798050829456234440935605840312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P00AtanShifted.lo) = q11EdgeS000G031082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082P00AtanValue_exact : atanI q11EdgeS000G031082P00AtanArgument = q11EdgeS000G031082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082P00AtanArgument q11EdgeS000G031082P00AtanMagnitude q11EdgeS000G031082P00AtanPositive q11EdgeS000G031082P00AtanValue
    q11EdgeS000G031082P00AtanMagnitude_exact q11EdgeS000G031082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P00AtanArgument = N3.frac (10780831531370295917799) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (0 : Int) * 276688093550000000000 ≤ (10780831531370295917799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10780831531370295917799 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P00AtanPositive.lo = N3.frac (4556605716113311549095969883029818202680410886411930358939717057749744919911565091647628651184690332363346815443391044293847656624635921243340212543858495775961750639544436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3b5451ffd25f975
  have hBridge10 : q11EdgeS000G031082P00AtanPositive.hi = N3.frac (4556605716115993646803182389870835634878495495735049723679539518119042141706219735968790337372402200806479933073520713388942331785663478256204798050829456234440935605840312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8358e5693474f53e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1698896252185 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4556605716113311549095969883029818202680410886411930358939717057749744919911565091647628651184690332363346815443391044293847656624635921243340212543858495775961750639544436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1949370928893297248297527253995300683377479374322648742957550903605806184008976480825806437718883045155843939423041933944825005407660546008913628806112753600112748749737951232 rfl
  have hInt13 : (4556605716113311549095969883029818202680410886411930358939717057749744919911565091647628651184690332363346815443391044293847656624635921243340212543858495775961750639544436807 : Int) * 1099511627776 < ((1698896252185 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 999626669760336962397355343876683392854493444957548325887946289912000753171994825668531588457524010021389874307476934027378821014527604592830041699156084799887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G031082P00AtanPositive.lo) = N3.frac (1698896252185) 1099511627776 := root129_rdn_cert (1698896252185 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1698896252187 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4556605716115993646803182389870835634878495495735049723679539518119042141706219735968790337372402200806479933073520713388942331785663478256204798050829456234440935605840312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1949370946151163889915257176231039073381504830071703804003292138683231240146805277867440772326137044936166094392310289103985306992856978840348887165423838905878453218101428223 rfl
  have hInt17 : (4556605716115993646803182389870835634878495495735049723679539518119042141706219735968790337372402200806479933073520713388942331785663478256204798050829456234440935605840312249 : Int) * 1099511627776 ≤ (1698896252187 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 999626652502470320779625421640945002850467989208493264842205054834575697034166028626897253850270010241067719338208578868218519429331171761394783339844999494121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G031082P00AtanPositive.hi) = N3.frac (1698896252187) 1099511627776 := root129_rup_cert (1698896252187 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082P00AtanValue.lo = N3.frac (1698896252185) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G031082P00AtanValue.hi = N3.frac (1698896252187) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1698896252185 : Int) * 1099511627776 = (1698896252185 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082P00AtanPositive.lo) = q11EdgeS000G031082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1698896252187 : Int) * 1099511627776 = (1698896252187 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082P00AtanPositive.hi) = q11EdgeS000G031082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082P00 : EV := ⟨⟨((-227773661397 : Rat) / 549755813888), ((-227773661395 : Rat) / 549755813888)⟩, ⟨((1689019729761 : Rat) / 2199023255552), ((1689019729763 : Rat) / 2199023255552)⟩, ⟨((1698896252185 : Rat) / 1099511627776), ((1698896252187 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G031082P00AtU_exact : edge q11EdgeS000G031082P00U q11EdgeS000G031082Y = q11EdgeS000G031082P00 := by
  refine q11Edge082_exact q11EdgeS000G031082P00U q11EdgeS000G031082Y q11EdgeS000G031082P00LogArgument q11EdgeS000G031082P00AtanArgument q11EdgeS000G031082P00LogValue q11EdgeS000G031082P00AtanValue q11EdgeS000G031082P00
    q11EdgeS000G031082P00LogArgument_exact q11EdgeS000G031082P00AtanArgument_exact q11EdgeS000G031082P00LogValue_exact q11EdgeS000G031082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P00U = N3.frac (10780831531370295917799) (5002919711718401005000) := rfl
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
  have hInt18 : (0 : Int) * 5002919711718401005000 ≤ (10780831531370295917799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10780831531370295917799 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082P00LogValue.lo = N3.frac (1689019729761) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G031082P00LogValue.hi = N3.frac (1689019729763) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689019729761 : Int) * (2199023255552 : Int) = (1689019729761 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.lo) = N3.frac (1689019729761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1689019729763 : Int) * (2199023255552 : Int) = (1689019729763 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.hi) = N3.frac (1689019729763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082P00AtanValue.lo = N3.frac (1698896252185) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G031082P00AtanValue.hi = N3.frac (1698896252187) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689019729761 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-510003525791 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.lo) - (1 : Rat)) = N3.frac (-510003525791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10780831531370295917799 : Int) * (-510003525791 : Int) * (11001536791728271502278928629760000 : Int) = (-5498262091957636739684504312454009 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.lo) - (1 : Rat))) = N3.frac (-5498262091957636739684504312454009) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (1698896252185 : Int) * (8594950618537712111155412992 : Int) = (734475570556730737354296875 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082P00AtanValue.lo) = N3.frac (734475570556730737354296875) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5498262091957636739684504312454009 : Int) * 8594950618537712111155412992 + (734475570556730737354296875 : Int) * 11001536791728271502278928629760000) * (11001536791728271502278928629760000 : Int) = (-4558133361645021395871004312454009 : Int) * 11001536791728271502278928629760000 * 8594950618537712111155412992 := rfl
  have hBridge57 : ((q11EdgeS000G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P00AtanValue.lo)) = N3.frac (-4558133361645021395871004312454009) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1689019729763 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-510003525789 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.hi) - (1 : Rat)) = N3.frac (-510003525789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10780831531370295917799 : Int) * (-510003525789 : Int) * (11001536791728271502278928629760000 : Int) = (-5498262091936075076621763720618411 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.hi) - (1 : Rat))) = N3.frac (-5498262091936075076621763720618411) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (1698896252187 : Int) * (8594950618537712111155412992 : Int) = (734475570557595387646640625 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082P00AtanValue.hi) = N3.frac (734475570557595387646640625) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (846272060902174730944532971520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5498262091936075076621763720618411 : Int) * 8594950618537712111155412992 + (734475570557595387646640625 : Int) * 11001536791728271502278928629760000) * (846272060902174730944532971520000 : Int) = (-350625643201719460033389516970647 : Int) * 11001536791728271502278928629760000 * 8594950618537712111155412992 := rfl
  have hBridge77 : ((q11EdgeS000G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P00AtanValue.hi)) = N3.frac (-350625643201719460033389516970647) (846272060902174730944532971520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11001536791728271502278928629760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-455547322794 : Int) * 11001536791728271502278928629760000 ≤ (-4558133361645021395871004312454009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9097687123854770219543690022486016 rfl
  have hInt80 : (-4558133361645021395871004312454009 : Int) * 1099511627776 < ((-455547322794 : Int)+1) * 11001536791728271502278928629760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1903849667873501282735238607273983 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P00AtanValue.lo))) = N3.frac (-455547322794) 1099511627776 := root129_rdn_cert (-455547322794 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (846272060902174730944532971520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-455547322790 : Int)-1) * 846272060902174730944532971520000 < (-350625643201719460033389516970647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78251008064854778713390530428927 rfl
  have hInt84 : (-350625643201719460033389516970647 : Int) * 1099511627776 ≤ (-455547322790 : Int) * 846272060902174730944532971520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 768021052837319952231142441091072 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P00AtanValue.hi))) = N3.frac (-455547322790) 1099511627776 := root129_rup_cert (-455547322790 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082P00.g.lo = N3.frac (-227773661397) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-455547322794 : Int) * 549755813888 = (-227773661397 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P00AtanValue.lo))) = q11EdgeS000G031082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082P00.g.hi = N3.frac (-227773661395) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-455547322790 : Int) * 549755813888 = (-227773661395 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P00AtanValue.hi))) = q11EdgeS000G031082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082P00.l.lo = N3.frac (1689019729761) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689019729761 : Int) * 2199023255552 = (1689019729761 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.lo) = q11EdgeS000G031082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082P00.l.hi = N3.frac (1689019729763) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1689019729763 : Int) * 2199023255552 = (1689019729763 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P00LogValue.hi) = q11EdgeS000G031082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082P00.a.lo = N3.frac (1698896252185) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1698896252185 : Int) * 1099511627776 = (1698896252185 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G031082P00AtanValue.lo = q11EdgeS000G031082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082P00.a.hi = N3.frac (1698896252187) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1698896252187 : Int) * 1099511627776 = (1698896252187 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G031082P00AtanValue.hi = q11EdgeS000G031082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082P00_exact : edge (q11EdgeS000G031082X - pinnedEdge 0) q11EdgeS000G031082Y = q11EdgeS000G031082P00 := by
  rw [q11EdgeS000G031082P00U_exact]
  exact q11EdgeS000G031082P00AtU_exact

end Li2Lean.P0.Q11Data
end
