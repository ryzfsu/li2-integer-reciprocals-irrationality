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
def q11EdgeS000G031082P02U : Rat := ((9530101603440695666549 : Rat) / 5002919711718401005000)
def q11EdgeS000G031082P02LogArgument : Rat := ((90899392873015252117224269426609067397569401 : Rat) / 25029205641900528618149519113985010025000000)
def q11EdgeS000G031082P02AtanArgument : Rat := ((9530101603440695666549 : Rat) / 276688093550000000000)
theorem q11EdgeS000G031082P02U_exact : q11EdgeS000G031082X - pinnedEdge 2 = q11EdgeS000G031082P02U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 32 - (16 : Int) * 5002919711718401005000) * (5002919711718401005000 : Int) = (9530101603440695666549 : Int) * 5002919711718401005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G031082X - pinnedEdge 2) = N3.frac (9530101603440695666549) (5002919711718401005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082P02U = N3.frac (9530101603440695666549) (5002919711718401005000) := rfl
  have hInt9 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9530101603440695666549 : Int) * 5002919711718401005000 = (9530101603440695666549 : Int) * 5002919711718401005000 := rfl
  have hBridge12 : (q11EdgeS000G031082X - pinnedEdge 2) = q11EdgeS000G031082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082P02LogArgument_exact : q11EdgeS000G031082P02U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082P02LogArgument := by
  have hBridge1 : q11EdgeS000G031082P02U = N3.frac (9530101603440695666549) (5002919711718401005000) := rfl
  have hInt2 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9530101603440695666549 : Int) * (9530101603440695666549 : Int) * (25029205641900528618149519113985010025000000 : Int) = (90822836571902918565621769426609067397569401 : Int) * 5002919711718401005000 * 5002919711718401005000 := rfl
  have hBridge6 : (q11EdgeS000G031082P02U * q11EdgeS000G031082P02U) = N3.frac (90822836571902918565621769426609067397569401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02U ^ 2) = (q11EdgeS000G031082P02U * q11EdgeS000G031082P02U) := pow_two q11EdgeS000G031082P02U
  have hBridge8 : (q11EdgeS000G031082P02U ^ 2) = N3.frac (90822836571902918565621769426609067397569401) (25029205641900528618149519113985010025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90822836571902918565621769426609067397569401 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 25029205641900528618149519113985010025000000) * (25029205641900528618149519113985010025000000 : Int) = (90899392873015252117224269426609067397569401 : Int) * 25029205641900528618149519113985010025000000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082P02U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (90899392873015252117224269426609067397569401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082P02LogArgument = N3.frac (90899392873015252117224269426609067397569401) (25029205641900528618149519113985010025000000) := rfl
  have hInt23 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90899392873015252117224269426609067397569401 : Int) * 25029205641900528618149519113985010025000000 = (90899392873015252117224269426609067397569401 : Int) * 25029205641900528618149519113985010025000000 := rfl
  have hBridge26 : ((q11EdgeS000G031082P02U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082P02AtanArgument_exact : q11EdgeS000G031082P02U / q11EdgeS000G031082Y = q11EdgeS000G031082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G031082P02U = N3.frac (9530101603440695666549) (5002919711718401005000) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9530101603440695666549 : Int) * 1000583942343680201 * (276688093550000000000 : Int) = (9530101603440695666549 : Int) * 5002919711718401005000 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082P02U / q11EdgeS000G031082Y) = N3.frac (9530101603440695666549) (276688093550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082P02AtanArgument = N3.frac (9530101603440695666549) (276688093550000000000) := rfl
  have hInt10 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9530101603440695666549 : Int) * 276688093550000000000 = (9530101603440695666549 : Int) * 276688093550000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082P02U / q11EdgeS000G031082Y) = q11EdgeS000G031082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082P02LogK : Int := 2
def q11EdgeS000G031082P02LogDown : Rat := ((249570793545 : Rat) / 274877906944)
def q11EdgeS000G031082P02LogUp : Rat := ((998283174181 : Rat) / 1099511627776)
def q11EdgeS000G031082P02LogY : Rat := ((-25307113399 : Rat) / 524448700489)
theorem q11EdgeS000G031082P02LogK_exact : logRed q11EdgeS000G031082P02LogArgument = q11EdgeS000G031082P02LogK := by
  have hBridge1 : q11EdgeS000G031082P02LogArgument = N3.frac (90899392873015252117224269426609067397569401) (25029205641900528618149519113985010025000000) := rfl
  have hInt2 : (25029205641900528618149519113985010025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2752805882279357703258609032774885465209399 : Int) * 90899392873015252117224269426609067397569401 + (9997456051004671812308821670419961531504004 : Int) * 25029205641900528618149519113985010025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082P02LogArgument.num = (90899392873015252117224269426609067397569401 : Int) ∧ q11EdgeS000G031082P02LogArgument.den = (25029205641900528618149519113985010025000000 : Nat) := N3.canonical hInt2 (-2752805882279357703258609032774885465209399) (9997456051004671812308821670419961531504004) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90899392873015252117224269426609067397569401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90899392873015252117224269426609067397569401 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90899392873015252117224269426609067397569401 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (90899392873015252117224269426609067397569401 : Int) * 1 * (100116822567602114472598076455940040100000000 : Int) = (90899392873015252117224269426609067397569401 : Int) * 25029205641900528618149519113985010025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082P02LogArgument / pow2z (2 : Int)) = N3.frac (90899392873015252117224269426609067397569401) (100116822567602114472598076455940040100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (90899392873015252117224269426609067397569401 : Int) * 3 ≤ (4 : Int) * 100116822567602114472598076455940040100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127769111651362701538719497543932958207291797 rfl
  have hBridge42 : (q11EdgeS000G031082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100116822567602114472598076455940040100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100116822567602114472598076455940040099999999 rfl
  have hInt45 : (2 : Int) * 100116822567602114472598076455940040100000000 ≤ (90899392873015252117224269426609067397569401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72464533483841527406476655367947121992708203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G031082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G031082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90899392873015252117224269426609067397569401 : Int) - (Nat.log2 25029205641900528618149519113985010025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G031082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G031082P02LogDown_exact : rdn (q11EdgeS000G031082P02LogArgument / pow2z q11EdgeS000G031082P02LogK) = q11EdgeS000G031082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G031082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P02LogArgument = N3.frac (90899392873015252117224269426609067397569401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100116822567602114472598076455940040100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90899392873015252117224269426609067397569401 : Int) * 1 * (100116822567602114472598076455940040100000000 : Int) = (90899392873015252117224269426609067397569401 : Int) * 25029205641900528618149519113985010025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P02LogArgument / pow2z q11EdgeS000G031082P02LogK) = N3.frac (90899392873015252117224269426609067397569401) (100116822567602114472598076455940040100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100116822567602114472598076455940040100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998283174180 : Int) * 100116822567602114472598076455940040100000000 ≤ (90899392873015252117224269426609067397569401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57436653699362448305177715518339621439282176 rfl
  have hInt18 : (90899392873015252117224269426609067397569401 : Int) * 1099511627776 < ((998283174180 : Int)+1) * 100116822567602114472598076455940040100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42680168868239666167420360937600418660717823 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082P02LogArgument / pow2z q11EdgeS000G031082P02LogK)) = N3.frac (998283174180) 1099511627776 := root129_rdn_cert (998283174180 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P02LogDown = N3.frac (249570793545) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998283174180 : Int) * 274877906944 = (249570793545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082P02LogArgument / pow2z q11EdgeS000G031082P02LogK)) = q11EdgeS000G031082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P02LogUp_exact : rup (q11EdgeS000G031082P02LogArgument / pow2z q11EdgeS000G031082P02LogK) = q11EdgeS000G031082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G031082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P02LogArgument = N3.frac (90899392873015252117224269426609067397569401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100116822567602114472598076455940040100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90899392873015252117224269426609067397569401 : Int) * 1 * (100116822567602114472598076455940040100000000 : Int) = (90899392873015252117224269426609067397569401 : Int) * 25029205641900528618149519113985010025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P02LogArgument / pow2z q11EdgeS000G031082P02LogK) = N3.frac (90899392873015252117224269426609067397569401) (100116822567602114472598076455940040100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100116822567602114472598076455940040100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998283174181 : Int)-1) * 100116822567602114472598076455940040100000000 < (90899392873015252117224269426609067397569401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57436653699362448305177715518339621439282175 rfl
  have hInt18 : (90899392873015252117224269426609067397569401 : Int) * 1099511627776 ≤ (998283174181 : Int) * 100116822567602114472598076455940040100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42680168868239666167420360937600418660717824 rfl
  have hBridge19 : (rup (q11EdgeS000G031082P02LogArgument / pow2z q11EdgeS000G031082P02LogK)) = N3.frac (998283174181) 1099511627776 := root129_rup_cert (998283174181 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P02LogUp = N3.frac (998283174181) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998283174181 : Int) * 1099511627776 = (998283174181 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082P02LogArgument / pow2z q11EdgeS000G031082P02LogK)) = q11EdgeS000G031082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P02LogY_exact : logCoordinate q11EdgeS000G031082P02LogDown = q11EdgeS000G031082P02LogY := by
  have hBridge1 : q11EdgeS000G031082P02LogDown = N3.frac (249570793545) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((249570793545 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-25307113399 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082P02LogDown - (1 : Rat)) = N3.frac (-25307113399) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((249570793545 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (524448700489 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082P02LogDown + (1 : Rat)) = N3.frac (524448700489) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-25307113399 : Int) * 274877906944 * (524448700489 : Int) = (-25307113399 : Int) * 274877906944 * (524448700489 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082P02LogDown - (1 : Rat)) / (q11EdgeS000G031082P02LogDown + (1 : Rat))) = N3.frac (-25307113399) (524448700489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082P02LogDown = ((q11EdgeS000G031082P02LogDown - (1 : Rat)) / (q11EdgeS000G031082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082P02LogDown = N3.frac (-25307113399) (524448700489) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt23 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-25307113399 : Int) * 524448700489 = (-25307113399 : Int) * 524448700489 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082P02LogDown = q11EdgeS000G031082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082P02LogH0 : Rat := ((779781204642065065639859308890951267026353630332815801291763983233242940155347845109109815926564878857425336634634752884 : Rat) / 779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495)
def q11EdgeS000G031082P02LogH1 : Rat := ((945617272387576978364605544978952443176057935577068581148815028232058194779039958821633195795589 : Rat) / 2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095)
def q11EdgeS000G031082P02LogH2 : Rat := ((2063366211603917185618722354964530530696669105054042099143800147955563424 : Rat) / 10299669300512028166482366923918328600329804169110004310577170512983437695)
def q11EdgeS000G031082P02LogH3 : Rat := ((1071856214431033885045772457119972559099018278777 : Rat) / 7489403841264094598801769321582465381361505211459)
def q11EdgeS000G031082P02LogH4 : Rat := ((3031274883787917725229140 : Rat) / 27229597505015482055072979)
def q11EdgeS000G031082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P02LogP1 : Rat := ((640449988589845333201 : Rat) / 275046439444600828839121)
def q11EdgeS000G031082P02LogP2 : Rat := ((410176187884733017488790420274998712906401 : Rat) / 75650543851152470694967366884671367488500052641)
def q11EdgeS000G031082P02LogP3 : Rat := ((262697334850603516647885940881239628110483407437310236970719601 : Rat) / 20807412728307127609055286714986522424908695291131321839549839420168561)
def q11EdgeS000G031082P02LogP4 : Rat := ((168244505107651801035865251895873262639821736980177863521216623057017159932586772801 : Rat) / 5723004784975142892192265714358496923663270662482917787879608743526935149603161924259771074881)
def q11EdgeS000G031082P02LogP5 : Rat := ((107752191376499770856058511103016704763053841329746706230344419423183485554585585370970528088651129066001 : Rat) / 1574092089031826426863847575536218698885102850403456662695304871540878682253722126700972757715343742788325965593219601)
def q11EdgeS000G031082P02LogP6 : Rat := ((69009889737610108952374849344916896820408221780222718841711039504814596976891070756916155139342020879708146548568215765599201 : Rat) / 432948424446117463827648689066443767139174828097147243346871102166519340341953982534416799190214033279993165382817283628978657364977652810721)
theorem q11EdgeS000G031082P02LogH6_exact : hsum (q11EdgeS000G031082P02LogY ^ 2) 6 0 = q11EdgeS000G031082P02LogH6 := by
  have hBridge1 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt2 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge6 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge8 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082P02LogH5_exact : hsum (q11EdgeS000G031082P02LogY ^ 2) 5 1 = q11EdgeS000G031082P02LogH5 := by
  have hBridge1 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt2 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge6 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge8 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (640449988589845333201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 275046439444600828839121 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH6)) = q11EdgeS000G031082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P02LogY ^ 2) 5 0 q11EdgeS000G031082P02LogH6 q11EdgeS000G031082P02LogH5 q11EdgeS000G031082P02LogH6_exact hBridge32
theorem q11EdgeS000G031082P02LogH4_exact : hsum (q11EdgeS000G031082P02LogY ^ 2) 4 2 = q11EdgeS000G031082P02LogH4 := by
  have hBridge1 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt2 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge6 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge8 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P02LogH4 = N3.frac (3031274883787917725229140) (27229597505015482055072979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3025510833890609117230331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (640449988589845333201 : Int) * (1 : Int) * (3025510833890609117230331 : Int) = (640449988589845333201 : Int) * 275046439444600828839121 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH5) = N3.frac (640449988589845333201) (3025510833890609117230331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3025510833890609117230331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27229597505015482055072979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3025510833890609117230331 + (640449988589845333201 : Int) * 9) * (27229597505015482055072979 : Int) = (3031274883787917725229140 : Int) * 9 * 3025510833890609117230331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH5)) = N3.frac (3031274883787917725229140) (27229597505015482055072979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27229597505015482055072979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27229597505015482055072979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3031274883787917725229140 : Int) * 27229597505015482055072979 = (3031274883787917725229140 : Int) * 27229597505015482055072979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH5)) = q11EdgeS000G031082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P02LogY ^ 2) 4 1 q11EdgeS000G031082P02LogH5 q11EdgeS000G031082P02LogH4 q11EdgeS000G031082P02LogH5_exact hBridge32
theorem q11EdgeS000G031082P02LogH3_exact : hsum (q11EdgeS000G031082P02LogY ^ 2) 3 3 = q11EdgeS000G031082P02LogH3 := by
  have hBridge1 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt2 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge6 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge8 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P02LogH3 = N3.frac (1071856214431033885045772457119972559099018278777) (7489403841264094598801769321582465381361505211459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P02LogH4 = N3.frac (3031274883787917725229140) (27229597505015482055072979) := rfl
  have hInt19 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27229597505015482055072979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7489403841264094598801769321582465381361505211459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (640449988589845333201 : Int) * (3031274883787917725229140 : Int) * (7489403841264094598801769321582465381361505211459 : Int) = (1941379964734656645519696893906076047374677140 : Int) * 275046439444600828839121 * 27229597505015482055072979 := rfl
  have hBridge23 : ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH4) = N3.frac (1941379964734656645519696893906076047374677140) (7489403841264094598801769321582465381361505211459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7489403841264094598801769321582465381361505211459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7489403841264094598801769321582465381361505211459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7489403841264094598801769321582465381361505211459 + (1941379964734656645519696893906076047374677140 : Int) * 7) * (7489403841264094598801769321582465381361505211459 : Int) = (1071856214431033885045772457119972559099018278777 : Int) * 7 * 7489403841264094598801769321582465381361505211459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH4)) = N3.frac (1071856214431033885045772457119972559099018278777) (7489403841264094598801769321582465381361505211459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7489403841264094598801769321582465381361505211459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7489403841264094598801769321582465381361505211459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1071856214431033885045772457119972559099018278777 : Int) * 7489403841264094598801769321582465381361505211459 = (1071856214431033885045772457119972559099018278777 : Int) * 7489403841264094598801769321582465381361505211459 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH4)) = q11EdgeS000G031082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P02LogY ^ 2) 3 2 q11EdgeS000G031082P02LogH4 q11EdgeS000G031082P02LogH3 q11EdgeS000G031082P02LogH4_exact hBridge32
theorem q11EdgeS000G031082P02LogH2_exact : hsum (q11EdgeS000G031082P02LogY ^ 2) 2 4 = q11EdgeS000G031082P02LogH2 := by
  have hBridge1 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt2 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge6 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge8 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P02LogH2 = N3.frac (2063366211603917185618722354964530530696669105054042099143800147955563424) (10299669300512028166482366923918328600329804169110004310577170512983437695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P02LogH3 = N3.frac (1071856214431033885045772457119972559099018278777) (7489403841264094598801769321582465381361505211459) := rfl
  have hInt19 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7489403841264094598801769321582465381361505211459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2059933860102405633296473384783665720065960833822000862115434102596687539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (640449988589845333201 : Int) * (1071856214431033885045772457119972559099018278777 : Int) * (2059933860102405633296473384783665720065960833822000862115434102596687539 : Int) = (686470300302310464449794036172962126141654246408247405673209071775177 : Int) * 275046439444600828839121 * 7489403841264094598801769321582465381361505211459 := rfl
  have hBridge23 : ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH3) = N3.frac (686470300302310464449794036172962126141654246408247405673209071775177) (2059933860102405633296473384783665720065960833822000862115434102596687539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2059933860102405633296473384783665720065960833822000862115434102596687539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10299669300512028166482366923918328600329804169110004310577170512983437695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2059933860102405633296473384783665720065960833822000862115434102596687539 + (686470300302310464449794036172962126141654246408247405673209071775177 : Int) * 5) * (10299669300512028166482366923918328600329804169110004310577170512983437695 : Int) = (2063366211603917185618722354964530530696669105054042099143800147955563424 : Int) * 5 * 2059933860102405633296473384783665720065960833822000862115434102596687539 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH3)) = N3.frac (2063366211603917185618722354964530530696669105054042099143800147955563424) (10299669300512028166482366923918328600329804169110004310577170512983437695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10299669300512028166482366923918328600329804169110004310577170512983437695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10299669300512028166482366923918328600329804169110004310577170512983437695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2063366211603917185618722354964530530696669105054042099143800147955563424 : Int) * 10299669300512028166482366923918328600329804169110004310577170512983437695 = (2063366211603917185618722354964530530696669105054042099143800147955563424 : Int) * 10299669300512028166482366923918328600329804169110004310577170512983437695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH3)) = q11EdgeS000G031082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P02LogY ^ 2) 2 3 q11EdgeS000G031082P02LogH3 q11EdgeS000G031082P02LogH2 q11EdgeS000G031082P02LogH3_exact hBridge32
theorem q11EdgeS000G031082P02LogH1_exact : hsum (q11EdgeS000G031082P02LogY ^ 2) 1 5 = q11EdgeS000G031082P02LogH1 := by
  have hBridge1 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt2 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge6 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge8 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P02LogH1 = N3.frac (945617272387576978364605544978952443176057935577068581148815028232058194779039958821633195795589) (2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P02LogH2 = N3.frac (2063366211603917185618722354964530530696669105054042099143800147955563424) (10299669300512028166482366923918328600329804169110004310577170512983437695) := rfl
  have hInt19 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10299669300512028166482366923918328600329804169110004310577170512983437695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (640449988589845333201 : Int) * (2063366211603917185618722354964530530696669105054042099143800147955563424 : Int) * (2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095 : Int) = (1321482866678401152881702109800450771618276267387146148679585550113895094518241318770968440224 : Int) * 275046439444600828839121 * 10299669300512028166482366923918328600329804169110004310577170512983437695 := rfl
  have hBridge23 : ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH2) = N3.frac (1321482866678401152881702109800450771618276267387146148679585550113895094518241318770968440224) (2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095 + (1321482866678401152881702109800450771618276267387146148679585550113895094518241318770968440224 : Int) * 3) * (2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095 : Int) = (945617272387576978364605544978952443176057935577068581148815028232058194779039958821633195795589 : Int) * 3 * 2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH2)) = N3.frac (945617272387576978364605544978952443176057935577068581148815028232058194779039958821633195795589) (2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (945617272387576978364605544978952443176057935577068581148815028232058194779039958821633195795589 : Int) * 2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095 = (945617272387576978364605544978952443176057935577068581148815028232058194779039958821633195795589 : Int) * 2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH2)) = q11EdgeS000G031082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P02LogY ^ 2) 1 4 q11EdgeS000G031082P02LogH2 q11EdgeS000G031082P02LogH1 q11EdgeS000G031082P02LogH2_exact hBridge32
theorem q11EdgeS000G031082P02LogH0_exact : hsum (q11EdgeS000G031082P02LogY ^ 2) 0 6 = q11EdgeS000G031082P02LogH0 := by
  have hBridge1 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt2 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge6 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge8 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P02LogH0 = N3.frac (779781204642065065639859308890951267026353630332815801291763983233242940155347845109109815926564878857425336634634752884) (779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P02LogH1 = N3.frac (945617272387576978364605544978952443176057935577068581148815028232058194779039958821633195795589) (2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095) := rfl
  have hInt19 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (640449988589845333201 : Int) * (945617272387576978364605544978952443176057935577068581148815028232058194779039958821633195795589 : Int) * (779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495 : Int) = (605620571310984342254759000523011078227719383104753257588071820507992439755392392128300857469726177203983665991050389 : Int) * 275046439444600828839121 * 2832887368562695731635171528607455977213318977929044305000406328045832899053565152508586682066095 := rfl
  have hBridge23 : ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH1) = N3.frac (605620571310984342254759000523011078227719383104753257588071820507992439755392392128300857469726177203983665991050389) (779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495 + (605620571310984342254759000523011078227719383104753257588071820507992439755392392128300857469726177203983665991050389 : Int) * 1) * (779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495 : Int) = (779781204642065065639859308890951267026353630332815801291763983233242940155347845109109815926564878857425336634634752884 : Int) * 1 * 779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH1)) = N3.frac (779781204642065065639859308890951267026353630332815801291763983233242940155347845109109815926564878857425336634634752884) (779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (779781204642065065639859308890951267026353630332815801291763983233242940155347845109109815926564878857425336634634752884 : Int) * 779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495 = (779781204642065065639859308890951267026353630332815801291763983233242940155347845109109815926564878857425336634634752884 : Int) * 779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P02LogY ^ 2) * q11EdgeS000G031082P02LogH1)) = q11EdgeS000G031082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P02LogY ^ 2) 0 5 q11EdgeS000G031082P02LogH1 q11EdgeS000G031082P02LogH0 q11EdgeS000G031082P02LogH1_exact hBridge32
theorem q11EdgeS000G031082P02LogP0_exact : (q11EdgeS000G031082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P02LogP0 := by
  have hBridge1 : q11EdgeS000G031082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082P02LogP1_exact : (q11EdgeS000G031082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P02LogP1 := by
  have hBridge1 : q11EdgeS000G031082P02LogP1 = N3.frac (640449988589845333201) (275046439444600828839121) := rfl
  have hBridge2 : q11EdgeS000G031082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt4 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge8 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge10 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (640449988589845333201 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 1 * 275046439444600828839121 := rfl
  have hBridge15 : (q11EdgeS000G031082P02LogP0 * (q11EdgeS000G031082P02LogY ^ 2)) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (640449988589845333201 : Int) * 275046439444600828839121 = (640449988589845333201 : Int) * 275046439444600828839121 := rfl
  have hBridge19 : (q11EdgeS000G031082P02LogP0 * (q11EdgeS000G031082P02LogY ^ 2)) = q11EdgeS000G031082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P02LogY ^ 2) 0 q11EdgeS000G031082P02LogP0 q11EdgeS000G031082P02LogP1 q11EdgeS000G031082P02LogP0_exact hBridge19
theorem q11EdgeS000G031082P02LogP2_exact : (q11EdgeS000G031082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P02LogP2 := by
  have hBridge1 : q11EdgeS000G031082P02LogP2 = N3.frac (410176187884733017488790420274998712906401) (75650543851152470694967366884671367488500052641) := rfl
  have hBridge2 : q11EdgeS000G031082P02LogP1 = N3.frac (640449988589845333201) (275046439444600828839121) := rfl
  have hBridge3 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt4 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge8 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge10 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge9.trans hBridge8
  have hInt11 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (75650543851152470694967366884671367488500052641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (640449988589845333201 : Int) * (640449988589845333201 : Int) * (75650543851152470694967366884671367488500052641 : Int) = (410176187884733017488790420274998712906401 : Int) * 275046439444600828839121 * 275046439444600828839121 := rfl
  have hBridge15 : (q11EdgeS000G031082P02LogP1 * (q11EdgeS000G031082P02LogY ^ 2)) = N3.frac (410176187884733017488790420274998712906401) (75650543851152470694967366884671367488500052641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (75650543851152470694967366884671367488500052641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (75650543851152470694967366884671367488500052641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (410176187884733017488790420274998712906401 : Int) * 75650543851152470694967366884671367488500052641 = (410176187884733017488790420274998712906401 : Int) * 75650543851152470694967366884671367488500052641 := rfl
  have hBridge19 : (q11EdgeS000G031082P02LogP1 * (q11EdgeS000G031082P02LogY ^ 2)) = q11EdgeS000G031082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P02LogY ^ 2) 1 q11EdgeS000G031082P02LogP1 q11EdgeS000G031082P02LogP2 q11EdgeS000G031082P02LogP1_exact hBridge19
theorem q11EdgeS000G031082P02LogP3_exact : (q11EdgeS000G031082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P02LogP3 := by
  have hBridge1 : q11EdgeS000G031082P02LogP3 = N3.frac (262697334850603516647885940881239628110483407437310236970719601) (20807412728307127609055286714986522424908695291131321839549839420168561) := rfl
  have hBridge2 : q11EdgeS000G031082P02LogP2 = N3.frac (410176187884733017488790420274998712906401) (75650543851152470694967366884671367488500052641) := rfl
  have hBridge3 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt4 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge8 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge10 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge9.trans hBridge8
  have hInt11 : (75650543851152470694967366884671367488500052641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20807412728307127609055286714986522424908695291131321839549839420168561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (410176187884733017488790420274998712906401 : Int) * (640449988589845333201 : Int) * (20807412728307127609055286714986522424908695291131321839549839420168561 : Int) = (262697334850603516647885940881239628110483407437310236970719601 : Int) * 75650543851152470694967366884671367488500052641 * 275046439444600828839121 := rfl
  have hBridge15 : (q11EdgeS000G031082P02LogP2 * (q11EdgeS000G031082P02LogY ^ 2)) = N3.frac (262697334850603516647885940881239628110483407437310236970719601) (20807412728307127609055286714986522424908695291131321839549839420168561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20807412728307127609055286714986522424908695291131321839549839420168561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20807412728307127609055286714986522424908695291131321839549839420168561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (262697334850603516647885940881239628110483407437310236970719601 : Int) * 20807412728307127609055286714986522424908695291131321839549839420168561 = (262697334850603516647885940881239628110483407437310236970719601 : Int) * 20807412728307127609055286714986522424908695291131321839549839420168561 := rfl
  have hBridge19 : (q11EdgeS000G031082P02LogP2 * (q11EdgeS000G031082P02LogY ^ 2)) = q11EdgeS000G031082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P02LogY ^ 2) 2 q11EdgeS000G031082P02LogP2 q11EdgeS000G031082P02LogP3 q11EdgeS000G031082P02LogP2_exact hBridge19
theorem q11EdgeS000G031082P02LogP4_exact : (q11EdgeS000G031082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P02LogP4 := by
  have hBridge1 : q11EdgeS000G031082P02LogP4 = N3.frac (168244505107651801035865251895873262639821736980177863521216623057017159932586772801) (5723004784975142892192265714358496923663270662482917787879608743526935149603161924259771074881) := rfl
  have hBridge2 : q11EdgeS000G031082P02LogP3 = N3.frac (262697334850603516647885940881239628110483407437310236970719601) (20807412728307127609055286714986522424908695291131321839549839420168561) := rfl
  have hBridge3 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt4 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge8 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge10 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge9.trans hBridge8
  have hInt11 : (20807412728307127609055286714986522424908695291131321839549839420168561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5723004784975142892192265714358496923663270662482917787879608743526935149603161924259771074881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (262697334850603516647885940881239628110483407437310236970719601 : Int) * (640449988589845333201 : Int) * (5723004784975142892192265714358496923663270662482917787879608743526935149603161924259771074881 : Int) = (168244505107651801035865251895873262639821736980177863521216623057017159932586772801 : Int) * 20807412728307127609055286714986522424908695291131321839549839420168561 * 275046439444600828839121 := rfl
  have hBridge15 : (q11EdgeS000G031082P02LogP3 * (q11EdgeS000G031082P02LogY ^ 2)) = N3.frac (168244505107651801035865251895873262639821736980177863521216623057017159932586772801) (5723004784975142892192265714358496923663270662482917787879608743526935149603161924259771074881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5723004784975142892192265714358496923663270662482917787879608743526935149603161924259771074881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5723004784975142892192265714358496923663270662482917787879608743526935149603161924259771074881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168244505107651801035865251895873262639821736980177863521216623057017159932586772801 : Int) * 5723004784975142892192265714358496923663270662482917787879608743526935149603161924259771074881 = (168244505107651801035865251895873262639821736980177863521216623057017159932586772801 : Int) * 5723004784975142892192265714358496923663270662482917787879608743526935149603161924259771074881 := rfl
  have hBridge19 : (q11EdgeS000G031082P02LogP3 * (q11EdgeS000G031082P02LogY ^ 2)) = q11EdgeS000G031082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P02LogY ^ 2) 3 q11EdgeS000G031082P02LogP3 q11EdgeS000G031082P02LogP4 q11EdgeS000G031082P02LogP3_exact hBridge19
theorem q11EdgeS000G031082P02LogP5_exact : (q11EdgeS000G031082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P02LogP5 := by
  have hBridge1 : q11EdgeS000G031082P02LogP5 = N3.frac (107752191376499770856058511103016704763053841329746706230344419423183485554585585370970528088651129066001) (1574092089031826426863847575536218698885102850403456662695304871540878682253722126700972757715343742788325965593219601) := rfl
  have hBridge2 : q11EdgeS000G031082P02LogP4 = N3.frac (168244505107651801035865251895873262639821736980177863521216623057017159932586772801) (5723004784975142892192265714358496923663270662482917787879608743526935149603161924259771074881) := rfl
  have hBridge3 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt4 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge8 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge10 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge9.trans hBridge8
  have hInt11 : (5723004784975142892192265714358496923663270662482917787879608743526935149603161924259771074881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1574092089031826426863847575536218698885102850403456662695304871540878682253722126700972757715343742788325965593219601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168244505107651801035865251895873262639821736980177863521216623057017159932586772801 : Int) * (640449988589845333201 : Int) * (1574092089031826426863847575536218698885102850403456662695304871540878682253722126700972757715343742788325965593219601 : Int) = (107752191376499770856058511103016704763053841329746706230344419423183485554585585370970528088651129066001 : Int) * 5723004784975142892192265714358496923663270662482917787879608743526935149603161924259771074881 * 275046439444600828839121 := rfl
  have hBridge15 : (q11EdgeS000G031082P02LogP4 * (q11EdgeS000G031082P02LogY ^ 2)) = N3.frac (107752191376499770856058511103016704763053841329746706230344419423183485554585585370970528088651129066001) (1574092089031826426863847575536218698885102850403456662695304871540878682253722126700972757715343742788325965593219601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1574092089031826426863847575536218698885102850403456662695304871540878682253722126700972757715343742788325965593219601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1574092089031826426863847575536218698885102850403456662695304871540878682253722126700972757715343742788325965593219601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107752191376499770856058511103016704763053841329746706230344419423183485554585585370970528088651129066001 : Int) * 1574092089031826426863847575536218698885102850403456662695304871540878682253722126700972757715343742788325965593219601 = (107752191376499770856058511103016704763053841329746706230344419423183485554585585370970528088651129066001 : Int) * 1574092089031826426863847575536218698885102850403456662695304871540878682253722126700972757715343742788325965593219601 := rfl
  have hBridge19 : (q11EdgeS000G031082P02LogP4 * (q11EdgeS000G031082P02LogY ^ 2)) = q11EdgeS000G031082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P02LogY ^ 2) 4 q11EdgeS000G031082P02LogP4 q11EdgeS000G031082P02LogP5 q11EdgeS000G031082P02LogP4_exact hBridge19
theorem q11EdgeS000G031082P02LogP6_exact : (q11EdgeS000G031082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P02LogP6 := by
  have hBridge1 : q11EdgeS000G031082P02LogP6 = N3.frac (69009889737610108952374849344916896820408221780222718841711039504814596976891070756916155139342020879708146548568215765599201) (432948424446117463827648689066443767139174828097147243346871102166519340341953982534416799190214033279993165382817283628978657364977652810721) := rfl
  have hBridge2 : q11EdgeS000G031082P02LogP5 = N3.frac (107752191376499770856058511103016704763053841329746706230344419423183485554585585370970528088651129066001) (1574092089031826426863847575536218698885102850403456662695304871540878682253722126700972757715343742788325965593219601) := rfl
  have hBridge3 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hInt4 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge8 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge10 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge9.trans hBridge8
  have hInt11 : (1574092089031826426863847575536218698885102850403456662695304871540878682253722126700972757715343742788325965593219601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (432948424446117463827648689066443767139174828097147243346871102166519340341953982534416799190214033279993165382817283628978657364977652810721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107752191376499770856058511103016704763053841329746706230344419423183485554585585370970528088651129066001 : Int) * (640449988589845333201 : Int) * (432948424446117463827648689066443767139174828097147243346871102166519340341953982534416799190214033279993165382817283628978657364977652810721 : Int) = (69009889737610108952374849344916896820408221780222718841711039504814596976891070756916155139342020879708146548568215765599201 : Int) * 1574092089031826426863847575536218698885102850403456662695304871540878682253722126700972757715343742788325965593219601 * 275046439444600828839121 := rfl
  have hBridge15 : (q11EdgeS000G031082P02LogP5 * (q11EdgeS000G031082P02LogY ^ 2)) = N3.frac (69009889737610108952374849344916896820408221780222718841711039504814596976891070756916155139342020879708146548568215765599201) (432948424446117463827648689066443767139174828097147243346871102166519340341953982534416799190214033279993165382817283628978657364977652810721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (432948424446117463827648689066443767139174828097147243346871102166519340341953982534416799190214033279993165382817283628978657364977652810721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (432948424446117463827648689066443767139174828097147243346871102166519340341953982534416799190214033279993165382817283628978657364977652810721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69009889737610108952374849344916896820408221780222718841711039504814596976891070756916155139342020879708146548568215765599201 : Int) * 432948424446117463827648689066443767139174828097147243346871102166519340341953982534416799190214033279993165382817283628978657364977652810721 = (69009889737610108952374849344916896820408221780222718841711039504814596976891070756916155139342020879708146548568215765599201 : Int) * 432948424446117463827648689066443767139174828097147243346871102166519340341953982534416799190214033279993165382817283628978657364977652810721 := rfl
  have hBridge19 : (q11EdgeS000G031082P02LogP5 * (q11EdgeS000G031082P02LogY ^ 2)) = q11EdgeS000G031082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P02LogY ^ 2) 5 q11EdgeS000G031082P02LogP5 q11EdgeS000G031082P02LogP6 q11EdgeS000G031082P02LogP5_exact hBridge19
def q11EdgeS000G031082P02LogPositive : QI := ⟨((1418051090217 : Rat) / 1099511627776), ((1418051090219 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P02LogPositive_exact : logPos q11EdgeS000G031082P02LogArgument q11EdgeS000G031082P02LogK = q11EdgeS000G031082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082P02LogArgument q11EdgeS000G031082P02LogK q11EdgeS000G031082P02LogDown q11EdgeS000G031082P02LogUp q11EdgeS000G031082P02LogY q11EdgeS000G031082P02LogH0 q11EdgeS000G031082P02LogP6 q11EdgeS000G031082P02LogPositive
    q11EdgeS000G031082P02LogDown_exact q11EdgeS000G031082P02LogUp_exact q11EdgeS000G031082P02LogY_exact q11EdgeS000G031082P02LogH0_exact q11EdgeS000G031082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P02LogDown = N3.frac (249570793545) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G031082P02LogUp = N3.frac (998283174181) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G031082P02LogY = N3.frac (-25307113399) (524448700489) := rfl
  have hBridge7 : q11EdgeS000G031082P02LogH0 = N3.frac (779781204642065065639859308890951267026353630332815801291763983233242940155347845109109815926564878857425336634634752884) (779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495) := rfl
  have hBridge8 : q11EdgeS000G031082P02LogP6 = N3.frac (69009889737610108952374849344916896820408221780222718841711039504814596976891070756916155139342020879708146548568215765599201) (432948424446117463827648689066443767139174828097147243346871102166519340341953982534416799190214033279993165382817283628978657364977652810721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (249570793545 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249570793544 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (524448700489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524448700488 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-25307113399 : Int) * 1 < (0 : Int) * 524448700489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25307113398 rfl
  have hBridge16 : q11EdgeS000G031082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G031082P02LogY) = N3.frac (25307113399) (524448700489) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-25307113399) (524448700489))
  have hInt18 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-25307113399 : Int) * (779781204642065065639859308890951267026353630332815801291763983233242940155347845109109815926564878857425336634634752884 : Int) * (408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055 : Int) = (-19734011372285565821684298024509072639618660844307895594269721808427613753027558592466529639597593645775560547388450722181730292716 : Int) * 524448700489 * 779175584070754081297604549890428255948125910949711048034175911412734947715592452716981515069095152680221352968643702495 := rfl
  have hBridge22 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogH0) = N3.frac (-19734011372285565821684298024509072639618660844307895594269721808427613753027558592466529639597593645775560547388450722181730292716) (408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-19734011372285565821684298024509072639618660844307895594269721808427613753027558592466529639597593645775560547388450722181730292716 : Int) * (408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055 : Int) = (-39468022744571131643368596049018145279237321688615791188539443616855227506055117184933059279195187291551121094776901444363460585432 : Int) * 1 * 408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogH0)) = N3.frac (-39468022744571131643368596049018145279237321688615791188539443616855227506055117184933059279195187291551121094776901444363460585432) (408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (432948424446117463827648689066443767139174828097147243346871102166519340341953982534416799190214033279993165382817283628978657364977652810721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227059238579526303505858818849320856252733959799328836421355200595418220526623279027213093052798617279463813867820184608946790877378518997108046737142569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25307113399 : Int) * (69009889737610108952374849344916896820408221780222718841711039504814596976891070756916155139342020879708146548568215765599201 : Int) * (227059238579526303505858818849320856252733959799328836421355200595418220526623279027213093052798617279463813867820184608946790877378518997108046737142569 : Int) = (1746441105242185382506495402727352772065253406064038001203275207938511812164664910115809901646405168648599802728726297467118582890794199 : Int) * 524448700489 * 432948424446117463827648689066443767139174828097147243346871102166519340341953982534416799190214033279993165382817283628978657364977652810721 := rfl
  have hBridge32 : ((-q11EdgeS000G031082P02LogY) * q11EdgeS000G031082P02LogP6) = N3.frac (1746441105242185382506495402727352772065253406064038001203275207938511812164664910115809901646405168648599802728726297467118582890794199) (227059238579526303505858818849320856252733959799328836421355200595418220526623279027213093052798617279463813867820184608946790877378518997108046737142569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (524448700489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-25307113399 : Int) * (-25307113399 : Int) * (275046439444600828839121 : Int) = (640449988589845333201 : Int) * 524448700489 * 524448700489 := rfl
  have hBridge37 : (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) = N3.frac (640449988589845333201) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G031082P02LogY ^ 2) = (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogY) := pow_two q11EdgeS000G031082P02LogY
  have hBridge39 : (q11EdgeS000G031082P02LogY ^ 2) = N3.frac (640449988589845333201) (275046439444600828839121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 275046439444600828839121 - (640449988589845333201 : Int) * 1) * (275046439444600828839121 : Int) = (274405989456010983505920 : Int) * 1 * 275046439444600828839121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G031082P02LogY ^ 2)) = N3.frac (274405989456010983505920) (275046439444600828839121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (227059238579526303505858818849320856252733959799328836421355200595418220526623279027213093052798617279463813867820184608946790877378518997108046737142569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (275046439444600828839121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (226530527547850626266994712604995193524939081847396910710870688540487659145994560637456980159116063020697612532377121134412590491532069765187472594042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (274405989456010983505920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1746441105242185382506495402727352772065253406064038001203275207938511812164664910115809901646405168648599802728726297467118582890794199 : Int) * 275046439444600828839121 * (226530527547850626266994712604995193524939081847396910710870688540487659145994560637456980159116063020697612532377121134412590491532069765187472594042880 : Int) = (1746441105242185382506495402727352772065253406064038001203275207938511812164664910115809901646405168648599802728726297467118582890794199 : Int) * 227059238579526303505858818849320856252733959799328836421355200595418220526623279027213093052798617279463813867820184608946790877378518997108046737142569 * (274405989456010983505920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G031082P02LogY) * q11EdgeS000G031082P02LogP6) / ((1 : Rat) - (q11EdgeS000G031082P02LogY ^ 2))) = N3.frac (1746441105242185382506495402727352772065253406064038001203275207938511812164664910115809901646405168648599802728726297467118582890794199) (226530527547850626266994712604995193524939081847396910710870688540487659145994560637456980159116063020697612532377121134412590491532069765187472594042880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (226530527547850626266994712604995193524939081847396910710870688540487659145994560637456980159116063020697612532377121134412590491532069765187472594042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (113265263773925313133497356302497596762469540923698455355435344270243829572997280318728490079558031510348806266188560567206295245766034882593736297021440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1746441105242185382506495402727352772065253406064038001203275207938511812164664910115809901646405168648599802728726297467118582890794199 : Int) * (113265263773925313133497356302497596762469540923698455355435344270243829572997280318728490079558031510348806266188560567206295245766034882593736297021440 : Int) = (1746441105242185382506495402727352772065253406064038001203275207938511812164664910115809901646405168648599802728726297467118582890794199 : Int) * 1 * 226530527547850626266994712604995193524939081847396910710870688540487659145994560637456980159116063020697612532377121134412590491532069765187472594042880 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G031082P02LogY) * q11EdgeS000G031082P02LogP6) / ((1 : Rat) - (q11EdgeS000G031082P02LogY ^ 2)))) = N3.frac (1746441105242185382506495402727352772065253406064038001203275207938511812164664910115809901646405168648599802728726297467118582890794199) (113265263773925313133497356302497596762469540923698455355435344270243829572997280318728490079558031510348806266188560567206295245766034882593736297021440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G031082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G031082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G031082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G031082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((998283174181 : Int) * 274877906944 - (249570793545 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS000G031082P02LogUp - q11EdgeS000G031082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998283174180 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (249570793545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (998283174180 : Int) = (1 : Int) * 1099511627776 * (249570793545 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G031082P02LogUp - q11EdgeS000G031082P02LogDown) / q11EdgeS000G031082P02LogDown) = N3.frac (1) (998283174180) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (113265263773925313133497356302497596762469540923698455355435344270243829572997280318728490079558031510348806266188560567206295245766034882593736297021440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (747550740907907066681082551596484138632298970096409805345873272183609275181782050103608034525083007968302121356844499743561548622055830225118659560341504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-39468022744571131643368596049018145279237321688615791188539443616855227506055117184933059279195187291551121094776901444363460585432 : Int) * 113265263773925313133497356302497596762469540923698455355435344270243829572997280318728490079558031510348806266188560567206295245766034882593736297021440 - (1746441105242185382506495402727352772065253406064038001203275207938511812164664910115809901646405168648599802728726297467118582890794199 : Int) * 408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055) * (747550740907907066681082551596484138632298970096409805345873272183609275181782050103608034525083007968302121356844499743561548622055830225118659560341504 : Int) = (-72201745553975929048069005341227941015873119003307274532627840883357520406417445047555834752442436964896810094879325446884551709699019295149072272826763 : Int) * 408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055 * 113265263773925313133497356302497596762469540923698455355435344270243829572997280318728490079558031510348806266188560567206295245766034882593736297021440 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P02LogY) * q11EdgeS000G031082P02LogP6) / ((1 : Rat) - (q11EdgeS000G031082P02LogY ^ 2))))) = N3.frac (-72201745553975929048069005341227941015873119003307274532627840883357520406417445047555834752442436964896810094879325446884551709699019295149072272826763) (747550740907907066681082551596484138632298970096409805345873272183609275181782050103608034525083007968302121356844499743561548622055830225118659560341504) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G031082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (747550740907907066681082551596484138632298970096409805345873272183609275181782050103608034525083007968302121356844499743561548622055830225118659560341504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (356459970907166989651242519186250752750539288566784765885292659847073209372416520168117539656201843246604023626730203506260656653430857765731172352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-72201745553975929048069005341227941015873119003307274532627840883357520406417445047555834752442436964896810094879325446884551709699019295149072272826763 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 747550740907907066681082551596484138632298970096409805345873272183609275181782050103608034525083007968302121356844499743561548622055830225118659560341504) * (356459970907166989651242519186250752750539288566784765885292659847073209372416520168117539656201843246604023626730203506260656653430857765731172352000000000000000000000 : Int) = (459729972466302861567130517263711098398193079827663915094577485642423821647461745937014339968589883381779254249091037601102745064377330181394548177023182323088101043193 : Int) * 747550740907907066681082551596484138632298970096409805345873272183609275181782050103608034525083007968302121356844499743561548622055830225118659560341504 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P02LogY) * q11EdgeS000G031082P02LogP6) / ((1 : Rat) - (q11EdgeS000G031082P02LogY ^ 2))))) + ((q11EdgeS000G031082P02LogK : Rat) * L2.lo)) = N3.frac (459729972466302861567130517263711098398193079827663915094577485642423821647461745937014339968589883381779254249091037601102745064377330181394548177023182323088101043193) (356459970907166989651242519186250752750539288566784765885292659847073209372416520168117539656201843246604023626730203506260656653430857765731172352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (113265263773925313133497356302497596762469540923698455355435344270243829572997280318728490079558031510348806266188560567206295245766034882593736297021440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3737753704539535333405412757982420693161494850482049026729366360918046375908910250518040172625415039841510606784222498717807743110279151125593297801707520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-39468022744571131643368596049018145279237321688615791188539443616855227506055117184933059279195187291551121094776901444363460585432 : Int) * 113265263773925313133497356302497596762469540923698455355435344270243829572997280318728490079558031510348806266188560567206295245766034882593736297021440 + (1746441105242185382506495402727352772065253406064038001203275207938511812164664910115809901646405168648599802728726297467118582890794199 : Int) * 408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055) * (3737753704539535333405412757982420693161494850482049026729366360918046375908910250518040172625415039841510606784222498717807743110279151125593297801707520 : Int) = (-361008727769879529975232080721904459650669015011253416356414404190279522615923501295999570894328117181030541811655496426835778452559463645918890571716681 : Int) * 408637622518664546566821765058648866171681318592525294971569814800436027454837820990157132880621323868231133937274572138356277020055 * 113265263773925313133497356302497596762469540923698455355435344270243829572997280318728490079558031510348806266188560567206295245766034882593736297021440 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P02LogY) * q11EdgeS000G031082P02LogP6) / ((1 : Rat) - (q11EdgeS000G031082P02LogY ^ 2))))) = N3.frac (-361008727769879529975232080721904459650669015011253416356414404190279522615923501295999570894328117181030541811655496426835778452559463645918890571716681) (3737753704539535333405412757982420693161494850482049026729366360918046375908910250518040172625415039841510606784222498717807743110279151125593297801707520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3737753704539535333405412757982420693161494850482049026729366360918046375908910250518040172625415039841510606784222498717807743110279151125593297801707520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998283174180 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3737753704539535333405412757982420693161494850482049026729366360918046375908910250518040172625415039841510606784222498717807743110279151125593297801707520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-361008727769879529975232080721904459650669015011253416356414404190279522615923501295999570894328117181030541811655496426835778452559463645918890571716681 : Int) * 998283174180 + (1 : Int) * 3737753704539535333405412757982420693161494850482049026729366360918046375908910250518040172625415039841510606784222498717807743110279151125593297801707520) * (3737753704539535333405412757982420693161494850482049026729366360918046375908910250518040172625415039841510606784222498717807743110279151125593297801707520 : Int) = (-361008727766135348162681984984092900056881511219989732122411091354107478659979715686487706236969979103967299447550372301759319780118646585657658441324617 : Int) * 3737753704539535333405412757982420693161494850482049026729366360918046375908910250518040172625415039841510606784222498717807743110279151125593297801707520 * 998283174180 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P02LogY) * q11EdgeS000G031082P02LogP6) / ((1 : Rat) - (q11EdgeS000G031082P02LogY ^ 2))))) + ((q11EdgeS000G031082P02LogUp - q11EdgeS000G031082P02LogDown) / q11EdgeS000G031082P02LogDown)) = N3.frac (-361008727766135348162681984984092900056881511219989732122411091354107478659979715686487706236969979103967299447550372301759319780118646585657658441324617) (3737753704539535333405412757982420693161494850482049026729366360918046375908910250518040172625415039841510606784222498717807743110279151125593297801707520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G031082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3737753704539535333405412757982420693161494850482049026729366360918046375908910250518040172625415039841510606784222498717807743110279151125593297801707520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (356459970907166989651242519186250752750539288566784765885292659847073209372416520168117539656201843246604023626730203506260656653430857765731172352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-361008727766135348162681984984092900056881511219989732122411091354107478659979715686487706236969979103967299447550372301759319780118646585657658441324617 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3737753704539535333405412757982420693161494850482049026729366360918046375908910250518040172625415039841510606784222498717807743110279151125593297801707520) * (356459970907166989651242519186250752750539288566784765885292659847073209372416520168117539656201843246604023626730203506260656653430857765731172352000000000000000000000 : Int) = (459729972466659945563439659293580738337434003643630662562290946828226683950772735533679489683733089617812963906006424279068525320834172116316129293606983239974543856647 : Int) * 3737753704539535333405412757982420693161494850482049026729366360918046375908910250518040172625415039841510606784222498717807743110279151125593297801707520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P02LogY) * q11EdgeS000G031082P02LogP6) / ((1 : Rat) - (q11EdgeS000G031082P02LogY ^ 2))))) + ((q11EdgeS000G031082P02LogUp - q11EdgeS000G031082P02LogDown) / q11EdgeS000G031082P02LogDown)) + ((q11EdgeS000G031082P02LogK : Rat) * L2.hi)) = N3.frac (459729972466659945563439659293580738337434003643630662562290946828226683950772735533679489683733089617812963906006424279068525320834172116316129293606983239974543856647) (356459970907166989651242519186250752750539288566784765885292659847073209372416520168117539656201843246604023626730203506260656653430857765731172352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (356459970907166989651242519186250752750539288566784765885292659847073209372416520168117539656201843246604023626730203506260656653430857765731172352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418051090217 : Int) * 356459970907166989651242519186250752750539288566784765885292659847073209372416520168117539656201843246604023626730203506260656653430857765731172352000000000000000000000 ≤ (459729972466302861567130517263711098398193079827663915094577485642423821647461745937014339968589883381779254249091037601102745064377330181394548177023182323088101043193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212068456464054393339439639755029831632760163069582767412780174511021501677146074241764207214345011741859976226101245983525631493583279915684517762227125057899114528768 rfl
  have hInt115 : (459729972466302861567130517263711098398193079827663915094577485642423821647461745937014339968589883381779254249091037601102745064377330181394548177023182323088101043193 : Int) * 1099511627776 < ((1418051090217 : Int)+1) * 356459970907166989651242519186250752750539288566784765885292659847073209372416520168117539656201843246604023626730203506260656653430857765731172352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144391514443112596311802879431220921117779125497201998472512485336051707695270445926353332441856831504744047400628957522735025159847577850046654589772874942100885471231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P02LogY) * q11EdgeS000G031082P02LogP6) / ((1 : Rat) - (q11EdgeS000G031082P02LogY ^ 2))))) + ((q11EdgeS000G031082P02LogK : Rat) * L2.lo))) = N3.frac (1418051090217) 1099511627776 := root129_rdn_cert (1418051090217 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (356459970907166989651242519186250752750539288566784765885292659847073209372416520168117539656201843246604023626730203506260656653430857765731172352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418051090219 : Int)-1) * 356459970907166989651242519186250752750539288566784765885292659847073209372416520168117539656201843246604023626730203506260656653430857765731172352000000000000000000000 < (459729972466659945563439659293580738337434003643630662562290946828226683950772735533679489683733089617812963906006424279068525320834172116316129293606983239974543856647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248226491591511333060141743246588961609824841816751714676587827217403098083430018581496073087241339378063253989991204680049984998117534556631919849161148625043767427071 rfl
  have hInt119 : (459729972466659945563439659293580738337434003643630662562290946828226683950772735533679489683733089617812963906006424279068525320834172116316129293606983239974543856647 : Int) * 1099511627776 ≤ (1418051090219 : Int) * 356459970907166989651242519186250752750539288566784765885292659847073209372416520168117539656201843246604023626730203506260656653430857765731172352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108233479315655656591100775939661791140714446750033051208704832629670111288986501586621466568960503868540769636738998826210671655313323209099252502838851374956232572928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P02LogY) * q11EdgeS000G031082P02LogP6) / ((1 : Rat) - (q11EdgeS000G031082P02LogY ^ 2))))) + ((q11EdgeS000G031082P02LogUp - q11EdgeS000G031082P02LogDown) / q11EdgeS000G031082P02LogDown)) + ((q11EdgeS000G031082P02LogK : Rat) * L2.hi))) = N3.frac (1418051090219) 1099511627776 := root129_rup_cert (1418051090219 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G031082P02LogPositive.lo = N3.frac (1418051090217) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G031082P02LogPositive.hi = N3.frac (1418051090219) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418051090217 : Int) * 1099511627776 = (1418051090217 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P02LogY) * q11EdgeS000G031082P02LogP6) / ((1 : Rat) - (q11EdgeS000G031082P02LogY ^ 2))))) + ((q11EdgeS000G031082P02LogK : Rat) * L2.lo))) = q11EdgeS000G031082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418051090219 : Int) * 1099511627776 = (1418051090219 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G031082P02LogY * q11EdgeS000G031082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P02LogY) * q11EdgeS000G031082P02LogP6) / ((1 : Rat) - (q11EdgeS000G031082P02LogY ^ 2))))) + ((q11EdgeS000G031082P02LogUp - q11EdgeS000G031082P02LogDown) / q11EdgeS000G031082P02LogDown)) + ((q11EdgeS000G031082P02LogK : Rat) * L2.hi))) = q11EdgeS000G031082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G031082P02LogValue : QI := ⟨((1418051090217 : Rat) / 1099511627776), ((1418051090219 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P02LogValue_exact : logI q11EdgeS000G031082P02LogArgument = q11EdgeS000G031082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082P02LogArgument q11EdgeS000G031082P02LogK q11EdgeS000G031082P02LogPositive q11EdgeS000G031082P02LogValue q11EdgeS000G031082P02LogK_exact q11EdgeS000G031082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P02LogArgument = N3.frac (90899392873015252117224269426609067397569401) (25029205641900528618149519113985010025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt7 : (0 : Int) * 25029205641900528618149519113985010025000000 < (90899392873015252117224269426609067397569401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90899392873015252117224269426609067397569400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P02LogPositive.lo = N3.frac (1418051090217) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G031082P02LogPositive.hi = N3.frac (1418051090219) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G031082P02LogValue.lo = N3.frac (1418051090217) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G031082P02LogValue.hi = N3.frac (1418051090219) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1418051090217 : Int) * 1099511627776 = (1418051090217 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G031082P02LogPositive.lo = q11EdgeS000G031082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1418051090219 : Int) * 1099511627776 = (1418051090219 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G031082P02LogPositive.hi = q11EdgeS000G031082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082P02AtanMagnitude : Rat := ((9530101603440695666549 : Rat) / 276688093550000000000)
def q11EdgeS000G031082P02AtanReduced : Rat := ((276688093550000000000 : Rat) / 9530101603440695666549)
def q11EdgeS000G031082P02AtanRatio : Rat := ((276688093550000000000 : Rat) / 9530101603440695666549)
def q11EdgeS000G031082P02AtanDown : Rat := ((31922196507 : Rat) / 1099511627776)
def q11EdgeS000G031082P02AtanUp : Rat := ((7980549127 : Rat) / 274877906944)
def q11EdgeS000G031082P02AtanIndex : Nat := 0
theorem q11EdgeS000G031082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082P02AtanArgument = q11EdgeS000G031082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082P02AtanArgument = N3.frac (9530101603440695666549) (276688093550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (0 : Int) * 276688093550000000000 ≤ (9530101603440695666549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530101603440695666549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082P02AtanMagnitude = N3.frac (9530101603440695666549) (276688093550000000000) := rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9530101603440695666549 : Int) * 276688093550000000000 = (9530101603440695666549 : Int) * 276688093550000000000 := rfl
  have hBridge11 : q11EdgeS000G031082P02AtanArgument = q11EdgeS000G031082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082P02AtanMagnitude = q11EdgeS000G031082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G031082P02AtanMagnitude = N3.frac (9530101603440695666549) (276688093550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (1 : Int) * 276688093550000000000 < (9530101603440695666549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9253413509890695666548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9530101603440695666549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9530101603440695666549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 276688093550000000000 * (9530101603440695666549 : Int) = (276688093550000000000 : Int) * 1 * (9530101603440695666549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082P02AtanMagnitude) = N3.frac (276688093550000000000) (9530101603440695666549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082P02AtanReduced = N3.frac (276688093550000000000) (9530101603440695666549) := rfl
  have hInt14 : (9530101603440695666549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9530101603440695666549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (276688093550000000000 : Int) * 9530101603440695666549 = (276688093550000000000 : Int) * 9530101603440695666549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082P02AtanMagnitude) = q11EdgeS000G031082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082P02AtanIndex_exact : atIdx q11EdgeS000G031082P02AtanReduced = q11EdgeS000G031082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G031082P02AtanReduced = N3.frac (276688093550000000000) (9530101603440695666549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9530101603440695666549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9530101603440695666548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (276688093550000000000 : Int) * 8 < (1 : Int) * 9530101603440695666549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7316596855040695666548 rfl
  have hBridge13 : q11EdgeS000G031082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082P02AtanIndex]
theorem q11EdgeS000G031082P02AtanRatio_exact : (q11EdgeS000G031082P02AtanReduced - (q11EdgeS000G031082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082P02AtanReduced * ((q11EdgeS000G031082P02AtanIndex : Rat) / 4)) = q11EdgeS000G031082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G031082P02AtanReduced = N3.frac (276688093550000000000) (9530101603440695666549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9530101603440695666549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9530101603440695666549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((276688093550000000000 : Int) * 1 - (0 : Int) * 9530101603440695666549) * (9530101603440695666549 : Int) = (276688093550000000000 : Int) * 9530101603440695666549 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082P02AtanReduced - ((q11EdgeS000G031082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (276688093550000000000) (9530101603440695666549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9530101603440695666549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276688093550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9530101603440695666549 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082P02AtanReduced * ((q11EdgeS000G031082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082P02AtanReduced * ((q11EdgeS000G031082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9530101603440695666549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9530101603440695666549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (276688093550000000000 : Int) * 1 * (9530101603440695666549 : Int) = (276688093550000000000 : Int) * 9530101603440695666549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P02AtanReduced - ((q11EdgeS000G031082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P02AtanReduced * ((q11EdgeS000G031082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (276688093550000000000) (9530101603440695666549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082P02AtanRatio = N3.frac (276688093550000000000) (9530101603440695666549) := rfl
  have hInt35 : (9530101603440695666549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9530101603440695666549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (276688093550000000000 : Int) * 9530101603440695666549 = (276688093550000000000 : Int) * 9530101603440695666549 := rfl
  have hBridge38 : ((q11EdgeS000G031082P02AtanReduced - ((q11EdgeS000G031082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P02AtanReduced * ((q11EdgeS000G031082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082P02AtanDown_exact : rdn q11EdgeS000G031082P02AtanRatio = q11EdgeS000G031082P02AtanDown := by
  have hBridge1 : q11EdgeS000G031082P02AtanRatio = N3.frac (276688093550000000000) (9530101603440695666549) := rfl
  have hInt2 : 0 < (9530101603440695666549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31922196507 : Int) * 9530101603440695666549 ≤ (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8688992056439475455657 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 < ((31922196507 : Int)+1) * 9530101603440695666549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 841109547001220210891 rfl
  have hBridge5 : (rdn q11EdgeS000G031082P02AtanRatio) = N3.frac (31922196507) 1099511627776 := root129_rdn_cert (31922196507 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31922196507 : Int) * 1099511627776 = (31922196507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082P02AtanRatio) = q11EdgeS000G031082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082P02AtanUp_exact : rup q11EdgeS000G031082P02AtanRatio = q11EdgeS000G031082P02AtanUp := by
  have hBridge1 : q11EdgeS000G031082P02AtanRatio = N3.frac (276688093550000000000) (9530101603440695666549) := rfl
  have hInt2 : 0 < (9530101603440695666549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31922196508 : Int)-1) * 9530101603440695666549 < (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8688992056439475455656 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 ≤ (31922196508 : Int) * 9530101603440695666549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 841109547001220210892 rfl
  have hBridge5 : (rup q11EdgeS000G031082P02AtanRatio) = N3.frac (31922196508) 1099511627776 := root129_rup_cert (31922196508 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P02AtanUp = N3.frac (7980549127) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31922196508 : Int) * 274877906944 = (7980549127 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082P02AtanRatio) = q11EdgeS000G031082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082P02AtanH0 : Rat := ((993887010367581122579719446434182779437148960156310143596489875921578368252195118522899677128172666013357701679438144134837 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G031082P02AtanH1 : Rat := ((821939351844545209526863320648358292896137646152447716606490041236402861055163612462567197808350281 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G031082P02AtanH2 : Rat := ((135965365652872521273708104667677808873200435756688166903598538509796164357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G031082P02AtanH3 : Rat := ((16065985454493146911895718638771503922022683902871 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G031082P02AtanH4 : Rat := ((13289012776092437214758495 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G031082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P02AtanP1 : Rat := ((1019026629831523001049 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G031082P02AtanP2 : Rat := ((1038415272305791803081282368915535255100401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G031082P02AtanP3 : Rat := ((1058172815303354261832577523515465037415634514497476223323320649 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G031082P02AtanP4 : Rat := ((1078306277757911740837549165284161547193536767679098307508300145390892335284590360801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G031082P02AtanP5 : Rat := ((1098822812149818951476444692365793779231225119545684438736635417927489290099071690840831260126865211480249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G031082P02AtanP6 : Rat := ((1119729707047026691463275041700164669788037968090164504597091920687681846579310331523849109461868304398593571669393696069781201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G031082P02AtanH6_exact : hsum (-q11EdgeS000G031082P02AtanDown ^ 2) 6 0 = q11EdgeS000G031082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31922196507 : Int) * (31922196507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02AtanDown ^ 2) = (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) := pow_two q11EdgeS000G031082P02AtanDown
  have hBridge8 : (q11EdgeS000G031082P02AtanDown ^ 2) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P02AtanDown ^ 2)) = N3.frac (-1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082P02AtanH5_exact : hsum (-q11EdgeS000G031082P02AtanDown ^ 2) 5 1 = q11EdgeS000G031082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31922196507 : Int) * (31922196507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02AtanDown ^ 2) = (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) := pow_two q11EdgeS000G031082P02AtanDown
  have hBridge8 : (q11EdgeS000G031082P02AtanDown ^ 2) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P02AtanDown ^ 2)) = N3.frac (-1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1019026629831523001049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH6)) = q11EdgeS000G031082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P02AtanDown ^ 2) 5 0 q11EdgeS000G031082P02AtanH6 q11EdgeS000G031082P02AtanH5 q11EdgeS000G031082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e3d6e5acc0ede3b6 : q11EdgeS000G031082P02AtanH4 = N3.frac (13289012776092437214758495) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanH4_exact : hsum (-q11EdgeS000G031082P02AtanDown ^ 2) 4 2 = q11EdgeS000G031082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31922196507 : Int) * (31922196507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02AtanDown ^ 2) = (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) := pow_two q11EdgeS000G031082P02AtanDown
  have hBridge8 : (q11EdgeS000G031082P02AtanDown ^ 2) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P02AtanDown ^ 2)) = N3.frac (-1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P02AtanH4 = N3.frac (13289012776092437214758495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3d6e5acc0ede3b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1019026629831523001049 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1019026629831523001049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH5) = N3.frac (-1019026629831523001049) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1019026629831523001049 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289012776092437214758495 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH5)) = N3.frac (13289012776092437214758495) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289012776092437214758495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289012776092437214758495 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH5)) = q11EdgeS000G031082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P02AtanDown ^ 2) 4 1 q11EdgeS000G031082P02AtanH5 q11EdgeS000G031082P02AtanH4 q11EdgeS000G031082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_831c85ae3205719b : q11EdgeS000G031082P02AtanH3 = N3.frac (16065985454493146911895718638771503922022683902871) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanH3_exact : hsum (-q11EdgeS000G031082P02AtanDown ^ 2) 3 3 = q11EdgeS000G031082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31922196507 : Int) * (31922196507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02AtanDown ^ 2) = (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) := pow_two q11EdgeS000G031082P02AtanDown
  have hBridge8 : (q11EdgeS000G031082P02AtanDown ^ 2) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P02AtanDown ^ 2)) = N3.frac (-1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P02AtanH3 = N3.frac (16065985454493146911895718638771503922022683902871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_831c85ae3205719b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P02AtanH4 = N3.frac (13289012776092437214758495) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3d6e5acc0ede3b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1019026629831523001049 : Int) * (13289012776092437214758495 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1504650878112169763544931586801327741796295695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH4) = N3.frac (-1504650878112169763544931586801327741796295695) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1504650878112169763544931586801327741796295695 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16065985454493146911895718638771503922022683902871 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH4)) = N3.frac (16065985454493146911895718638771503922022683902871) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16065985454493146911895718638771503922022683902871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16065985454493146911895718638771503922022683902871 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH4)) = q11EdgeS000G031082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P02AtanDown ^ 2) 3 2 q11EdgeS000G031082P02AtanH4 q11EdgeS000G031082P02AtanH3 q11EdgeS000G031082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de145e2d819f765f : q11EdgeS000G031082P02AtanH2 = N3.frac (135965365652872521273708104667677808873200435756688166903598538509796164357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanH2_exact : hsum (-q11EdgeS000G031082P02AtanDown ^ 2) 2 4 = q11EdgeS000G031082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31922196507 : Int) * (31922196507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02AtanDown ^ 2) = (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) := pow_two q11EdgeS000G031082P02AtanDown
  have hBridge8 : (q11EdgeS000G031082P02AtanDown ^ 2) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P02AtanDown ^ 2)) = N3.frac (-1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P02AtanH2 = N3.frac (135965365652872521273708104667677808873200435756688166903598538509796164357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de145e2d819f765f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P02AtanH3 = N3.frac (16065985454493146911895718638771503922022683902871) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_831c85ae3205719b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1019026629831523001049 : Int) * (16065985454493146911895718638771503922022683902871 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-16371667012614420841160577905383369103164860546898574353027797947111679 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH3) = N3.frac (-16371667012614420841160577905383369103164860546898574353027797947111679) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-16371667012614420841160577905383369103164860546898574353027797947111679 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135965365652872521273708104667677808873200435756688166903598538509796164357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH3)) = N3.frac (135965365652872521273708104667677808873200435756688166903598538509796164357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135965365652872521273708104667677808873200435756688166903598538509796164357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135965365652872521273708104667677808873200435756688166903598538509796164357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH3)) = q11EdgeS000G031082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P02AtanDown ^ 2) 2 3 q11EdgeS000G031082P02AtanH3 q11EdgeS000G031082P02AtanH2 q11EdgeS000G031082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4024b6a8b736dec7 : q11EdgeS000G031082P02AtanH1 = N3.frac (821939351844545209526863320648358292896137646152447716606490041236402861055163612462567197808350281) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanH1_exact : hsum (-q11EdgeS000G031082P02AtanDown ^ 2) 1 5 = q11EdgeS000G031082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31922196507 : Int) * (31922196507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02AtanDown ^ 2) = (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) := pow_two q11EdgeS000G031082P02AtanDown
  have hBridge8 : (q11EdgeS000G031082P02AtanDown ^ 2) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P02AtanDown ^ 2)) = N3.frac (-1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P02AtanH1 = N3.frac (821939351844545209526863320648358292896137646152447716606490041236402861055163612462567197808350281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4024b6a8b736dec7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P02AtanH2 = N3.frac (135965365652872521273708104667677808873200435756688166903598538509796164357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_de145e2d819f765f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1019026629831523001049 : Int) * (135965365652872521273708104667677808873200435756688166903598538509796164357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-138552328335057398406678742306423741967864984954533274373659258383911123460999765424401887410493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH2) = N3.frac (-138552328335057398406678742306423741967864984954533274373659258383911123460999765424401887410493) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-138552328335057398406678742306423741967864984954533274373659258383911123460999765424401887410493 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821939351844545209526863320648358292896137646152447716606490041236402861055163612462567197808350281 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH2)) = N3.frac (821939351844545209526863320648358292896137646152447716606490041236402861055163612462567197808350281) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821939351844545209526863320648358292896137646152447716606490041236402861055163612462567197808350281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821939351844545209526863320648358292896137646152447716606490041236402861055163612462567197808350281 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH2)) = q11EdgeS000G031082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P02AtanDown ^ 2) 1 4 q11EdgeS000G031082P02AtanH2 q11EdgeS000G031082P02AtanH1 q11EdgeS000G031082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0794aa70e9968a4d : q11EdgeS000G031082P02AtanH0 = N3.frac (993887010367581122579719446434182779437148960156310143596489875921578368252195118522899677128172666013357701679438144134837) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanH0_exact : hsum (-q11EdgeS000G031082P02AtanDown ^ 2) 0 6 = q11EdgeS000G031082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31922196507 : Int) * (31922196507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P02AtanDown ^ 2) = (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) := pow_two q11EdgeS000G031082P02AtanDown
  have hBridge8 : (q11EdgeS000G031082P02AtanDown ^ 2) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P02AtanDown ^ 2)) = N3.frac (-1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P02AtanH0 = N3.frac (993887010367581122579719446434182779437148960156310143596489875921578368252195118522899677128172666013357701679438144134837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0794aa70e9968a4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P02AtanH1 = N3.frac (821939351844545209526863320648358292896137646152447716606490041236402861055163612462567197808350281) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4024b6a8b736dec7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1019026629831523001049 : Int) * (821939351844545209526863320648358292896137646152447716606490041236402861055163612462567197808350281 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-279192695878684437809434786976792179787770082940908843313976346570966224288741409513783884680399089465019530069640814923 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH1) = N3.frac (-279192695878684437809434786976792179787770082940908843313976346570966224288741409513783884680399089465019530069640814923) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-279192695878684437809434786976792179787770082940908843313976346570966224288741409513783884680399089465019530069640814923 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993887010367581122579719446434182779437148960156310143596489875921578368252195118522899677128172666013357701679438144134837 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH1)) = N3.frac (993887010367581122579719446434182779437148960156310143596489875921578368252195118522899677128172666013357701679438144134837) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993887010367581122579719446434182779437148960156310143596489875921578368252195118522899677128172666013357701679438144134837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993887010367581122579719446434182779437148960156310143596489875921578368252195118522899677128172666013357701679438144134837 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P02AtanDown ^ 2)) * q11EdgeS000G031082P02AtanH1)) = q11EdgeS000G031082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P02AtanDown ^ 2) 0 5 q11EdgeS000G031082P02AtanH1 q11EdgeS000G031082P02AtanH0 q11EdgeS000G031082P02AtanH1_exact hBridge33
theorem q11EdgeS000G031082P02AtanP0_exact : (q11EdgeS000G031082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G031082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4eacaaebe7f4e97a : q11EdgeS000G031082P02AtanP1 = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanP1_exact : (q11EdgeS000G031082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G031082P02AtanP1 = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4eacaaebe7f4e97a
  have hBridge2 : q11EdgeS000G031082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31922196507 : Int) * (31922196507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P02AtanDown ^ 2) = (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) := pow_two q11EdgeS000G031082P02AtanDown
  have hBridge10 : (q11EdgeS000G031082P02AtanDown ^ 2) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1019026629831523001049 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P02AtanP0 * (q11EdgeS000G031082P02AtanDown ^ 2)) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1019026629831523001049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1019026629831523001049 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P02AtanP0 * (q11EdgeS000G031082P02AtanDown ^ 2)) = q11EdgeS000G031082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P02AtanDown ^ 2) 0 q11EdgeS000G031082P02AtanP0 q11EdgeS000G031082P02AtanP1 q11EdgeS000G031082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9c4a05bd64905608 : q11EdgeS000G031082P02AtanP2 = N3.frac (1038415272305791803081282368915535255100401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanP2_exact : (q11EdgeS000G031082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G031082P02AtanP2 = N3.frac (1038415272305791803081282368915535255100401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c4a05bd64905608
  have hBridge2 : q11EdgeS000G031082P02AtanP1 = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4eacaaebe7f4e97a
  have hBridge3 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31922196507 : Int) * (31922196507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P02AtanDown ^ 2) = (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) := pow_two q11EdgeS000G031082P02AtanDown
  have hBridge10 : (q11EdgeS000G031082P02AtanDown ^ 2) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1019026629831523001049 : Int) * (1019026629831523001049 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1038415272305791803081282368915535255100401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P02AtanP1 * (q11EdgeS000G031082P02AtanDown ^ 2)) = N3.frac (1038415272305791803081282368915535255100401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1038415272305791803081282368915535255100401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1038415272305791803081282368915535255100401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P02AtanP1 * (q11EdgeS000G031082P02AtanDown ^ 2)) = q11EdgeS000G031082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P02AtanDown ^ 2) 1 q11EdgeS000G031082P02AtanP1 q11EdgeS000G031082P02AtanP2 q11EdgeS000G031082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_264289a02115ff32 : q11EdgeS000G031082P02AtanP3 = N3.frac (1058172815303354261832577523515465037415634514497476223323320649) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanP3_exact : (q11EdgeS000G031082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G031082P02AtanP3 = N3.frac (1058172815303354261832577523515465037415634514497476223323320649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_264289a02115ff32
  have hBridge2 : q11EdgeS000G031082P02AtanP2 = N3.frac (1038415272305791803081282368915535255100401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9c4a05bd64905608
  have hBridge3 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31922196507 : Int) * (31922196507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P02AtanDown ^ 2) = (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) := pow_two q11EdgeS000G031082P02AtanDown
  have hBridge10 : (q11EdgeS000G031082P02AtanDown ^ 2) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1038415272305791803081282368915535255100401 : Int) * (1019026629831523001049 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1058172815303354261832577523515465037415634514497476223323320649 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P02AtanP2 * (q11EdgeS000G031082P02AtanDown ^ 2)) = N3.frac (1058172815303354261832577523515465037415634514497476223323320649) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1058172815303354261832577523515465037415634514497476223323320649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1058172815303354261832577523515465037415634514497476223323320649 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P02AtanP2 * (q11EdgeS000G031082P02AtanDown ^ 2)) = q11EdgeS000G031082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P02AtanDown ^ 2) 2 q11EdgeS000G031082P02AtanP2 q11EdgeS000G031082P02AtanP3 q11EdgeS000G031082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_73601fed535f9e51 : q11EdgeS000G031082P02AtanP4 = N3.frac (1078306277757911740837549165284161547193536767679098307508300145390892335284590360801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanP4_exact : (q11EdgeS000G031082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G031082P02AtanP4 = N3.frac (1078306277757911740837549165284161547193536767679098307508300145390892335284590360801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73601fed535f9e51
  have hBridge2 : q11EdgeS000G031082P02AtanP3 = N3.frac (1058172815303354261832577523515465037415634514497476223323320649) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_264289a02115ff32
  have hBridge3 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31922196507 : Int) * (31922196507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P02AtanDown ^ 2) = (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) := pow_two q11EdgeS000G031082P02AtanDown
  have hBridge10 : (q11EdgeS000G031082P02AtanDown ^ 2) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1058172815303354261832577523515465037415634514497476223323320649 : Int) * (1019026629831523001049 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1078306277757911740837549165284161547193536767679098307508300145390892335284590360801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P02AtanP3 * (q11EdgeS000G031082P02AtanDown ^ 2)) = N3.frac (1078306277757911740837549165284161547193536767679098307508300145390892335284590360801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1078306277757911740837549165284161547193536767679098307508300145390892335284590360801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1078306277757911740837549165284161547193536767679098307508300145390892335284590360801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P02AtanP3 * (q11EdgeS000G031082P02AtanDown ^ 2)) = q11EdgeS000G031082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P02AtanDown ^ 2) 3 q11EdgeS000G031082P02AtanP3 q11EdgeS000G031082P02AtanP4 q11EdgeS000G031082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ed552cc362e47032 : q11EdgeS000G031082P02AtanP5 = N3.frac (1098822812149818951476444692365793779231225119545684438736635417927489290099071690840831260126865211480249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanP5_exact : (q11EdgeS000G031082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G031082P02AtanP5 = N3.frac (1098822812149818951476444692365793779231225119545684438736635417927489290099071690840831260126865211480249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed552cc362e47032
  have hBridge2 : q11EdgeS000G031082P02AtanP4 = N3.frac (1078306277757911740837549165284161547193536767679098307508300145390892335284590360801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73601fed535f9e51
  have hBridge3 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31922196507 : Int) * (31922196507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P02AtanDown ^ 2) = (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) := pow_two q11EdgeS000G031082P02AtanDown
  have hBridge10 : (q11EdgeS000G031082P02AtanDown ^ 2) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1078306277757911740837549165284161547193536767679098307508300145390892335284590360801 : Int) * (1019026629831523001049 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1098822812149818951476444692365793779231225119545684438736635417927489290099071690840831260126865211480249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P02AtanP4 * (q11EdgeS000G031082P02AtanDown ^ 2)) = N3.frac (1098822812149818951476444692365793779231225119545684438736635417927489290099071690840831260126865211480249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1098822812149818951476444692365793779231225119545684438736635417927489290099071690840831260126865211480249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1098822812149818951476444692365793779231225119545684438736635417927489290099071690840831260126865211480249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P02AtanP4 * (q11EdgeS000G031082P02AtanDown ^ 2)) = q11EdgeS000G031082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P02AtanDown ^ 2) 4 q11EdgeS000G031082P02AtanP4 q11EdgeS000G031082P02AtanP5 q11EdgeS000G031082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b9a5dc616af095b5 : q11EdgeS000G031082P02AtanP6 = N3.frac (1119729707047026691463275041700164669788037968090164504597091920687681846579310331523849109461868304398593571669393696069781201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanP6_exact : (q11EdgeS000G031082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G031082P02AtanP6 = N3.frac (1119729707047026691463275041700164669788037968090164504597091920687681846579310331523849109461868304398593571669393696069781201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b9a5dc616af095b5
  have hBridge2 : q11EdgeS000G031082P02AtanP5 = N3.frac (1098822812149818951476444692365793779231225119545684438736635417927489290099071690840831260126865211480249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed552cc362e47032
  have hBridge3 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31922196507 : Int) * (31922196507 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1019026629831523001049 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P02AtanDown ^ 2) = (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanDown) := pow_two q11EdgeS000G031082P02AtanDown
  have hBridge10 : (q11EdgeS000G031082P02AtanDown ^ 2) = N3.frac (1019026629831523001049) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1098822812149818951476444692365793779231225119545684438736635417927489290099071690840831260126865211480249 : Int) * (1019026629831523001049 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1119729707047026691463275041700164669788037968090164504597091920687681846579310331523849109461868304398593571669393696069781201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P02AtanP5 * (q11EdgeS000G031082P02AtanDown ^ 2)) = N3.frac (1119729707047026691463275041700164669788037968090164504597091920687681846579310331523849109461868304398593571669393696069781201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1119729707047026691463275041700164669788037968090164504597091920687681846579310331523849109461868304398593571669393696069781201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1119729707047026691463275041700164669788037968090164504597091920687681846579310331523849109461868304398593571669393696069781201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P02AtanP5 * (q11EdgeS000G031082P02AtanDown ^ 2)) = q11EdgeS000G031082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P02AtanDown ^ 2) 5 q11EdgeS000G031082P02AtanP5 q11EdgeS000G031082P02AtanP6 q11EdgeS000G031082P02AtanP5_exact hBridge19
def q11EdgeS000G031082P02AtanSeries : QI := ⟨((498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197 : Rat) / (5005 * 2 ^ 520)), ((498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G031082P02AtanShifted : QI := ⟨((498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197 : Rat) / (5005 * 2 ^ 520)), ((498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G031082P02AtanPositive : QI := ⟨((505186687827250816289412822729715583502318393090331450688550824410141289372091058883396134257883441424010240644364202363806101387596624308816670574512864329492326168336968673 : Rat) / (95462799072265625 * 2 ^ 520)), ((505186687827548827146189067470823930619165405983151474202856149453356347396715803449619496220033678668117769681877183644083706320568689262222985430786002658330194525594670111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G031082P02AtanValue : QI := ⟨((1695195594413 : Rat) / 1099511627776), ((1695195594415 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d28559d4fd942d3e : q11EdgeS000G031082P02AtanSeries.lo = N3.frac (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e18fe2cefd15a772 : q11EdgeS000G031082P02AtanSeries.hi = N3.frac (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanSeries_exact : atser q11EdgeS000G031082P02AtanRatio = q11EdgeS000G031082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082P02AtanRatio q11EdgeS000G031082P02AtanDown q11EdgeS000G031082P02AtanUp q11EdgeS000G031082P02AtanH0 q11EdgeS000G031082P02AtanP6 q11EdgeS000G031082P02AtanSeries
    q11EdgeS000G031082P02AtanDown_exact q11EdgeS000G031082P02AtanUp_exact q11EdgeS000G031082P02AtanH0_exact q11EdgeS000G031082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P02AtanDown = N3.frac (31922196507) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P02AtanUp = N3.frac (7980549127) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G031082P02AtanH0 = N3.frac (993887010367581122579719446434182779437148960156310143596489875921578368252195118522899677128172666013357701679438144134837) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0794aa70e9968a4d
  have hBridge7 : q11EdgeS000G031082P02AtanP6 = N3.frac (1119729707047026691463275041700164669788037968090164504597091920687681846579310331523849109461868304398593571669393696069781201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b9a5dc616af095b5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (31922196507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31922196507 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (31922196507 : Int) * (993887010367581122579719446434182779437148960156310143596489875921578368252195118522899677128172666013357701679438144134837 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (31727056450708670897253458942001243127148107961940445839924537534604672392946982707594159072732381270304484839892908358423656218414359 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanH0) = N3.frac (31727056450708670897253458942001243127148107961940445839924537534604672392946982707594159072732381270304484839892908358423656218414359) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31922196507 : Int) * (1119729707047026691463275041700164669788037968090164504597091920687681846579310331523849109461868304398593571669393696069781201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (35744231743080728734964725254941275963232514055351226809704673152934238480801370163439628029258713036366796449257373603486589082816464907 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanP6) = N3.frac (35744231743080728734964725254941275963232514055351226809704673152934238480801370163439628029258713036366796449257373603486589082816464907) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (35744231743080728734964725254941275963232514055351226809704673152934238480801370163439628029258713036366796449257373603486589082816464907 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (35744231743080728734964725254941275963232514055351226809704673152934238480801370163439628029258713036366796449257373603486589082816464907 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanP6) / (13 : Rat)) = N3.frac (35744231743080728734964725254941275963232514055351226809704673152934238480801370163439628029258713036366796449257373603486589082816464907) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((31727056450708670897253458942001243127148107961940445839924537534604672392946982707594159072732381270304484839892908358423656218414359 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (35744231743080728734964725254941275963232514055351226809704673152934238480801370163439628029258713036366796449257373603486589082816464907 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanH0) - ((q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanP6) / (13 : Rat))) = N3.frac (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((31727056450708670897253458942001243127148107961940445839924537534604672392946982707594159072732381270304484839892908358423656218414359 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (35744231743080728734964725254941275963232514055351226809704673152934238480801370163439628029258713036366796449257373603486589082816464907 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (498623550407223639035007627364209446397686793098118507062445290970052292814895884334431818419753026970234272986352958122998375677831321512525753699742115944587 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanH0) + ((q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanP6) / (13 : Rat))) = N3.frac (498623550407223639035007627364209446397686793098118507062445290970052292814895884334431818419753026970234272986352958122998375677831321512525753699742115944587) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7980549127 : Int) * 1099511627776 - (31922196507 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G031082P02AtanUp - q11EdgeS000G031082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((498623550407223639035007627364209446397686793098118507062445290970052292814895884334431818419753026970234272986352958122998375677831321512525753699742115944587 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanH0) + ((q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P02AtanUp - q11EdgeS000G031082P02AtanDown)) = N3.frac (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082P02AtanSeries.lo = N3.frac (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d28559d4fd942d3e
  have hBridge52 : q11EdgeS000G031082P02AtanSeries.hi = N3.frac (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e18fe2cefd15a772
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanH0) - ((q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanP6) / (13 : Rat))) = q11EdgeS000G031082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanH0) + ((q11EdgeS000G031082P02AtanDown * q11EdgeS000G031082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P02AtanUp - q11EdgeS000G031082P02AtanDown)) = q11EdgeS000G031082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_790845cdbb334fd3 : q11EdgeS000G031082P02AtanShifted.lo = N3.frac (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_773fd33f105f0451 : q11EdgeS000G031082P02AtanShifted.hi = N3.frac (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanShifted_exact : atanS q11EdgeS000G031082P02AtanReduced = q11EdgeS000G031082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082P02AtanReduced q11EdgeS000G031082P02AtanRatio q11EdgeS000G031082P02AtanIndex q11EdgeS000G031082P02AtanSeries q11EdgeS000G031082P02AtanShifted
    q11EdgeS000G031082P02AtanIndex_exact q11EdgeS000G031082P02AtanRatio_exact q11EdgeS000G031082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P02AtanSeries.lo = N3.frac (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d28559d4fd942d3e
  have hBridge5 : q11EdgeS000G031082P02AtanSeries.hi = N3.frac (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e18fe2cefd15a772
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082P02AtanSeries.lo) = N3.frac (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082P02AtanSeries.hi) = N3.frac (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082P02AtanShifted.lo = N3.frac (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_790845cdbb334fd3
  have hBridge17 : q11EdgeS000G031082P02AtanShifted.hi = N3.frac (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_773fd33f105f0451
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082P02AtanSeries.lo) = q11EdgeS000G031082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082P02AtanSeries.hi) = q11EdgeS000G031082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_45a5434d044f8de3 : q11EdgeS000G031082P02AtanPositive.lo = N3.frac (505186687827250816289412822729715583502318393090331450688550824410141289372091058883396134257883441424010240644364202363806101387596624308816670574512864329492326168336968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_489114fe3dbd7b9c : q11EdgeS000G031082P02AtanPositive.hi = N3.frac (505186687827548827146189067470823930619165405983151474202856149453356347396715803449619496220033678668117769681877183644083706320568689262222985430786002658330194525594670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P02AtanPositive_exact : atanP q11EdgeS000G031082P02AtanMagnitude = q11EdgeS000G031082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082P02AtanMagnitude q11EdgeS000G031082P02AtanReduced q11EdgeS000G031082P02AtanShifted q11EdgeS000G031082P02AtanPositive
    q11EdgeS000G031082P02AtanReduced_exact q11EdgeS000G031082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P02AtanMagnitude = N3.frac (9530101603440695666549) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (1 : Int) * 276688093550000000000 < (9530101603440695666549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9253413509890695666548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082P02AtanShifted.lo = N3.frac (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_790845cdbb334fd3
  have hBridge24 : q11EdgeS000G031082P02AtanShifted.hi = N3.frac (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_773fd33f105f0451
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (498623550422847990529339168482274340532801590458390240766483471580102373397820869887224745348455159016067050302007891913261015825423038630800591567700098275467 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505186687827250816289412822729715583502318393090331450688550824410141289372091058883396134257883441424010240644364202363806101387596624308816670574512864329492326168336968673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P02AtanShifted.hi) = N3.frac (505186687827250816289412822729715583502318393090331450688550824410141289372091058883396134257883441424010240644364202363806101387596624308816670574512864329492326168336968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (498623550407223639007484568922037285271763954651813724570756255147431848171423286006672454789535971944385759403823749084995942411903143837841080105973437966197 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505186687827548827146189067470823930619165405983151474202856149453356347396715803449619496220033678668117769681877183644083706320568689262222985430786002658330194525594670111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P02AtanShifted.lo) = N3.frac (505186687827548827146189067470823930619165405983151474202856149453356347396715803449619496220033678668117769681877183644083706320568689262222985430786002658330194525594670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082P02AtanPositive.lo = N3.frac (505186687827250816289412822729715583502318393090331450688550824410141289372091058883396134257883441424010240644364202363806101387596624308816670574512864329492326168336968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45a5434d044f8de3
  have hBridge46 : q11EdgeS000G031082P02AtanPositive.hi = N3.frac (505186687827548827146189067470823930619165405983151474202856149453356347396715803449619496220033678668117769681877183644083706320568689262222985430786002658330194525594670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_489114fe3dbd7b9c
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (505186687827250816289412822729715583502318393090331450688550824410141289372091058883396134257883441424010240644364202363806101387596624308816670574512864329492326168336968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505186687827250816289412822729715583502318393090331450688550824410141289372091058883396134257883441424010240644364202363806101387596624308816670574512864329492326168336968673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P02AtanShifted.hi) = q11EdgeS000G031082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (505186687827548827146189067470823930619165405983151474202856149453356347396715803449619496220033678668117769681877183644083706320568689262222985430786002658330194525594670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505186687827548827146189067470823930619165405983151474202856149453356347396715803449619496220033678668117769681877183644083706320568689262222985430786002658330194525594670111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P02AtanShifted.lo) = q11EdgeS000G031082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082P02AtanValue_exact : atanI q11EdgeS000G031082P02AtanArgument = q11EdgeS000G031082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082P02AtanArgument q11EdgeS000G031082P02AtanMagnitude q11EdgeS000G031082P02AtanPositive q11EdgeS000G031082P02AtanValue
    q11EdgeS000G031082P02AtanMagnitude_exact q11EdgeS000G031082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P02AtanArgument = N3.frac (9530101603440695666549) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (0 : Int) * 276688093550000000000 ≤ (9530101603440695666549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530101603440695666549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P02AtanPositive.lo = N3.frac (505186687827250816289412822729715583502318393090331450688550824410141289372091058883396134257883441424010240644364202363806101387596624308816670574512864329492326168336968673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45a5434d044f8de3
  have hBridge10 : q11EdgeS000G031082P02AtanPositive.hi = N3.frac (505186687827548827146189067470823930619165405983151474202856149453356347396715803449619496220033678668117769681877183644083706320568689262222985430786002658330194525594670111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_489114fe3dbd7b9c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1695195594413 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (505186687827250816289412822729715583502318393090331450688550824410141289372091058883396134257883441424010240644364202363806101387596624308816670574512864329492326168336968673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133503675887741559591213459066650939313509140455670884374312855802888601626508834348648051943828885912819995939876428699710351219967798809664494966349920248901416527748661248 rfl
  have hInt13 : (505186687827250816289412822729715583502318393090331450688550824410141289372091058883396134257883441424010240644364202363806101387596624308816670574512864329492326168336968673 : Int) * 1099511627776 < ((1695195594413 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 194162723962662241597106829585791735823376728353239901052964610143534391393599088595167284297994120217983761141292334408312296160275329034973690645346617351098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G031082P02AtanPositive.lo) = N3.frac (1695195594413) 1099511627776 := root129_rdn_cert (1695195594413 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1695195594415 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (505186687827548827146189067470823930619165405983151474202856149453356347396715803449619496220033678668117769681877183644083706320568689262222985430786002658330194525594670111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 133503678266307013507491611239503882724425948867204059077201382945909598182860651207881369035255396195100853067353550602450214295503514503476118159194382527319828135344603135 rfl
  have hInt17 : (505186687827548827146189067470823930619165405983151474202856149453356347396715803449619496220033678668117769681877183644083706320568689262222985430786002658330194525594670111 : Int) * 1099511627776 ≤ (1695195594415 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 194162721584096787680828677412938792412459919941706726350076083000513394837247271735933967206567609935702904013815212505572433084739613341162067452502155072680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G031082P02AtanPositive.hi) = N3.frac (1695195594415) 1099511627776 := root129_rup_cert (1695195594415 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082P02AtanValue.lo = N3.frac (1695195594413) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G031082P02AtanValue.hi = N3.frac (1695195594415) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695195594413 : Int) * 1099511627776 = (1695195594413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082P02AtanPositive.lo) = q11EdgeS000G031082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695195594415 : Int) * 1099511627776 = (1695195594415 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082P02AtanPositive.hi) = q11EdgeS000G031082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082P02 : EV := ⟨⟨((-81260838489 : Rat) / 137438953472), ((-650086707909 : Rat) / 1099511627776)⟩, ⟨((1418051090217 : Rat) / 2199023255552), ((1418051090219 : Rat) / 2199023255552)⟩, ⟨((1695195594413 : Rat) / 1099511627776), ((1695195594415 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G031082P02AtU_exact : edge q11EdgeS000G031082P02U q11EdgeS000G031082Y = q11EdgeS000G031082P02 := by
  refine q11Edge082_exact q11EdgeS000G031082P02U q11EdgeS000G031082Y q11EdgeS000G031082P02LogArgument q11EdgeS000G031082P02AtanArgument q11EdgeS000G031082P02LogValue q11EdgeS000G031082P02AtanValue q11EdgeS000G031082P02
    q11EdgeS000G031082P02LogArgument_exact q11EdgeS000G031082P02AtanArgument_exact q11EdgeS000G031082P02LogValue_exact q11EdgeS000G031082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P02U = N3.frac (9530101603440695666549) (5002919711718401005000) := rfl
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
  have hInt18 : (0 : Int) * 5002919711718401005000 ≤ (9530101603440695666549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9530101603440695666549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082P02LogValue.lo = N3.frac (1418051090217) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G031082P02LogValue.hi = N3.frac (1418051090219) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1418051090217 : Int) * (2199023255552 : Int) = (1418051090217 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.lo) = N3.frac (1418051090217) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1418051090219 : Int) * (2199023255552 : Int) = (1418051090219 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.hi) = N3.frac (1418051090219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082P02AtanValue.lo = N3.frac (1695195594413) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G031082P02AtanValue.hi = N3.frac (1695195594415) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1418051090217 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780972165335 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.lo) - (1 : Rat)) = N3.frac (-780972165335) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9530101603440695666549 : Int) * (-780972165335 : Int) * (2200307358345654300455785725952000 : Int) = (-1488548817020327116192704731375783 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1488548817020327116192704731375783) (2200307358345654300455785725952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (1695195594413 : Int) * (8594950618537712111155412992 : Int) = (732875683144518752087734375 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082P02AtanValue.lo) = N3.frac (732875683144518752087734375) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1488548817020327116192704731375783 : Int) * 8594950618537712111155412992 + (732875683144518752087734375 : Int) * 2200307358345654300455785725952000) * (2200307358345654300455785725952000 : Int) = (-1300932642135330315658244731375783 : Int) * 2200307358345654300455785725952000 * 8594950618537712111155412992 := rfl
  have hBridge57 : ((q11EdgeS000G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P02AtanValue.lo)) = N3.frac (-1300932642135330315658244731375783) (2200307358345654300455785725952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1418051090219 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-780972165333 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.hi) - (1 : Rat)) = N3.frac (-780972165333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9530101603440695666549 : Int) * (-780972165333 : Int) * (11001536791728271502278928629760000 : Int) = (-7442744085082575377756642265545817 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.hi) - (1 : Rat))) = N3.frac (-7442744085082575377756642265545817) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (1695195594415 : Int) * (8594950618537712111155412992 : Int) = (732875683145383402380078125 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082P02AtanValue.hi) = N3.frac (732875683145383402380078125) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-7442744085082575377756642265545817 : Int) * 8594950618537712111155412992 + (732875683145383402380078125 : Int) * 11001536791728271502278928629760000) * (11001536791728271502278928629760000 : Int) = (-6504663210656484622710142265545817 : Int) * 11001536791728271502278928629760000 * 8594950618537712111155412992 := rfl
  have hBridge77 : ((q11EdgeS000G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P02AtanValue.hi)) = N3.frac (-6504663210656484622710142265545817) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2200307358345654300455785725952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-650086707912 : Int) * 2200307358345654300455785725952000 ≤ (-1300932642135330315658244731375783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326162906090498187453675855675392 rfl
  have hInt80 : (-1300932642135330315658244731375783 : Int) * 1099511627776 < ((-650086707912 : Int)+1) * 2200307358345654300455785725952000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1874144452255156113002109870276607 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P02AtanValue.lo))) = N3.frac (-650086707912) 1099511627776 := root129_rdn_cert (-650086707912 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11001536791728271502278928629760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-650086707909 : Int)-1) * 11001536791728271502278928629760000 < (-6504663210656484622710142265545817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1801543105237036467707962623787007 rfl
  have hInt84 : (-6504663210656484622710142265545817 : Int) * 1099511627776 ≤ (-650086707909 : Int) * 11001536791728271502278928629760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9199993686491235034570966005972992 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P02AtanValue.hi))) = N3.frac (-650086707909) 1099511627776 := root129_rup_cert (-650086707909 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082P02.g.lo = N3.frac (-81260838489) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-650086707912 : Int) * 137438953472 = (-81260838489 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P02AtanValue.lo))) = q11EdgeS000G031082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082P02.g.hi = N3.frac (-650086707909) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-650086707909 : Int) * 1099511627776 = (-650086707909 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P02AtanValue.hi))) = q11EdgeS000G031082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082P02.l.lo = N3.frac (1418051090217) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1418051090217 : Int) * 2199023255552 = (1418051090217 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.lo) = q11EdgeS000G031082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082P02.l.hi = N3.frac (1418051090219) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1418051090219 : Int) * 2199023255552 = (1418051090219 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P02LogValue.hi) = q11EdgeS000G031082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082P02.a.lo = N3.frac (1695195594413) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1695195594413 : Int) * 1099511627776 = (1695195594413 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G031082P02AtanValue.lo = q11EdgeS000G031082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082P02.a.hi = N3.frac (1695195594415) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1695195594415 : Int) * 1099511627776 = (1695195594415 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G031082P02AtanValue.hi = q11EdgeS000G031082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082P02_exact : edge (q11EdgeS000G031082X - pinnedEdge 2) q11EdgeS000G031082Y = q11EdgeS000G031082P02 := by
  rw [q11EdgeS000G031082P02U_exact]
  exact q11EdgeS000G031082P02AtU_exact

end Li2Lean.P0.Q11Data
end
