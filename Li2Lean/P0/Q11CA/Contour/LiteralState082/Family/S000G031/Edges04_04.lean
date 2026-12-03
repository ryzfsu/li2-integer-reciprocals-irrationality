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
def q11EdgeS000G031082P04U : Rat := ((8279371675511095415299 : Rat) / 5002919711718401005000)
def q11EdgeS000G031082P04LogArgument : Rat := ((68624551642367736986161523035189657283259401 : Rat) / 25029205641900528618149519113985010025000000)
def q11EdgeS000G031082P04AtanArgument : Rat := ((8279371675511095415299 : Rat) / 276688093550000000000)
theorem q11EdgeS000G031082P04U_exact : q11EdgeS000G031082X - pinnedEdge 4 = q11EdgeS000G031082P04U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 32 - (24 : Int) * 5002919711718401005000) * (5002919711718401005000 : Int) = (8279371675511095415299 : Int) * 5002919711718401005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G031082X - pinnedEdge 4) = N3.frac (8279371675511095415299) (5002919711718401005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082P04U = N3.frac (8279371675511095415299) (5002919711718401005000) := rfl
  have hInt9 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8279371675511095415299 : Int) * 5002919711718401005000 = (8279371675511095415299 : Int) * 5002919711718401005000 := rfl
  have hBridge12 : (q11EdgeS000G031082X - pinnedEdge 4) = q11EdgeS000G031082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082P04LogArgument_exact : q11EdgeS000G031082P04U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082P04LogArgument := by
  have hBridge1 : q11EdgeS000G031082P04U = N3.frac (8279371675511095415299) (5002919711718401005000) := rfl
  have hInt2 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8279371675511095415299 : Int) * (8279371675511095415299 : Int) * (25029205641900528618149519113985010025000000 : Int) = (68547995341255403434559023035189657283259401 : Int) * 5002919711718401005000 * 5002919711718401005000 := rfl
  have hBridge6 : (q11EdgeS000G031082P04U * q11EdgeS000G031082P04U) = N3.frac (68547995341255403434559023035189657283259401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04U ^ 2) = (q11EdgeS000G031082P04U * q11EdgeS000G031082P04U) := pow_two q11EdgeS000G031082P04U
  have hBridge8 : (q11EdgeS000G031082P04U ^ 2) = N3.frac (68547995341255403434559023035189657283259401) (25029205641900528618149519113985010025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68547995341255403434559023035189657283259401 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 25029205641900528618149519113985010025000000) * (25029205641900528618149519113985010025000000 : Int) = (68624551642367736986161523035189657283259401 : Int) * 25029205641900528618149519113985010025000000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082P04U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (68624551642367736986161523035189657283259401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082P04LogArgument = N3.frac (68624551642367736986161523035189657283259401) (25029205641900528618149519113985010025000000) := rfl
  have hInt23 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68624551642367736986161523035189657283259401 : Int) * 25029205641900528618149519113985010025000000 = (68624551642367736986161523035189657283259401 : Int) * 25029205641900528618149519113985010025000000 := rfl
  have hBridge26 : ((q11EdgeS000G031082P04U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082P04AtanArgument_exact : q11EdgeS000G031082P04U / q11EdgeS000G031082Y = q11EdgeS000G031082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G031082P04U = N3.frac (8279371675511095415299) (5002919711718401005000) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8279371675511095415299 : Int) * 1000583942343680201 * (276688093550000000000 : Int) = (8279371675511095415299 : Int) * 5002919711718401005000 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082P04U / q11EdgeS000G031082Y) = N3.frac (8279371675511095415299) (276688093550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082P04AtanArgument = N3.frac (8279371675511095415299) (276688093550000000000) := rfl
  have hInt10 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8279371675511095415299 : Int) * 276688093550000000000 = (8279371675511095415299 : Int) * 276688093550000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082P04U / q11EdgeS000G031082Y) = q11EdgeS000G031082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082P04LogK : Int := 2
def q11EdgeS000G031082P04LogDown : Rat := ((753654486295 : Rat) / 1099511627776)
def q11EdgeS000G031082P04LogUp : Rat := ((94206810787 : Rat) / 137438953472)
def q11EdgeS000G031082P04LogY : Rat := ((-345857141481 : Rat) / 1853166114071)
theorem q11EdgeS000G031082P04LogK_exact : logRed q11EdgeS000G031082P04LogArgument = q11EdgeS000G031082P04LogK := by
  have hBridge1 : q11EdgeS000G031082P04LogArgument = N3.frac (68624551642367736986161523035189657283259401) (25029205641900528618149519113985010025000000) := rfl
  have hInt2 : (25029205641900528618149519113985010025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3894278084525550346607980539097119828899399 : Int) * 68624551642367736986161523035189657283259401 + (10677250063177479315605682736061653229668370 : Int) * 25029205641900528618149519113985010025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082P04LogArgument.num = (68624551642367736986161523035189657283259401 : Int) ∧ q11EdgeS000G031082P04LogArgument.den = (25029205641900528618149519113985010025000000 : Nat) := N3.canonical hInt2 (-3894278084525550346607980539097119828899399) (10677250063177479315605682736061653229668370) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68624551642367736986161523035189657283259401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68624551642367736986161523035189657283259401 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68624551642367736986161523035189657283259401 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25029205641900528618149519113985010025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25029205641900528618149519113985010025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25029205641900528618149519113985010025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50058411283801057236299038227970020050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68624551642367736986161523035189657283259401 : Int) * 1 * (50058411283801057236299038227970020050000000 : Int) = (68624551642367736986161523035189657283259401 : Int) * 25029205641900528618149519113985010025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082P04LogArgument / pow2z (1 : Int)) = N3.frac (68624551642367736986161523035189657283259401) (50058411283801057236299038227970020050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50058411283801057236299038227970020050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50058411283801057236299038227970020049999999 rfl
  have hInt41 : (4 : Int) * 50058411283801057236299038227970020050000000 < (68624551642367736986161523035189657283259401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5640009791898982013288416193688891649778202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G031082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G031082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68624551642367736986161523035189657283259401 : Int) - (Nat.log2 25029205641900528618149519113985010025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G031082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G031082P04LogDown_exact : rdn (q11EdgeS000G031082P04LogArgument / pow2z q11EdgeS000G031082P04LogK) = q11EdgeS000G031082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G031082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P04LogArgument = N3.frac (68624551642367736986161523035189657283259401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100116822567602114472598076455940040100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68624551642367736986161523035189657283259401 : Int) * 1 * (100116822567602114472598076455940040100000000 : Int) = (68624551642367736986161523035189657283259401 : Int) * 25029205641900528618149519113985010025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P04LogArgument / pow2z q11EdgeS000G031082P04LogK) = N3.frac (68624551642367736986161523035189657283259401) (100116822567602114472598076455940040100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100116822567602114472598076455940040100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753654486295 : Int) * 100116822567602114472598076455940040100000000 ≤ (68624551642367736986161523035189657283259401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24090207638208413074075085508917478864722176 rfl
  have hInt18 : (68624551642367736986161523035189657283259401 : Int) * 1099511627776 < ((753654486295 : Int)+1) * 100116822567602114472598076455940040100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76026614929393701398522990947022561235277823 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082P04LogArgument / pow2z q11EdgeS000G031082P04LogK)) = N3.frac (753654486295) 1099511627776 := root129_rdn_cert (753654486295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P04LogDown = N3.frac (753654486295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753654486295 : Int) * 1099511627776 = (753654486295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082P04LogArgument / pow2z q11EdgeS000G031082P04LogK)) = q11EdgeS000G031082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P04LogUp_exact : rup (q11EdgeS000G031082P04LogArgument / pow2z q11EdgeS000G031082P04LogK) = q11EdgeS000G031082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G031082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P04LogArgument = N3.frac (68624551642367736986161523035189657283259401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100116822567602114472598076455940040100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68624551642367736986161523035189657283259401 : Int) * 1 * (100116822567602114472598076455940040100000000 : Int) = (68624551642367736986161523035189657283259401 : Int) * 25029205641900528618149519113985010025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P04LogArgument / pow2z q11EdgeS000G031082P04LogK) = N3.frac (68624551642367736986161523035189657283259401) (100116822567602114472598076455940040100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100116822567602114472598076455940040100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753654486296 : Int)-1) * 100116822567602114472598076455940040100000000 < (68624551642367736986161523035189657283259401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24090207638208413074075085508917478864722175 rfl
  have hInt18 : (68624551642367736986161523035189657283259401 : Int) * 1099511627776 ≤ (753654486296 : Int) * 100116822567602114472598076455940040100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76026614929393701398522990947022561235277824 rfl
  have hBridge19 : (rup (q11EdgeS000G031082P04LogArgument / pow2z q11EdgeS000G031082P04LogK)) = N3.frac (753654486296) 1099511627776 := root129_rup_cert (753654486296 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P04LogUp = N3.frac (94206810787) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753654486296 : Int) * 137438953472 = (94206810787 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082P04LogArgument / pow2z q11EdgeS000G031082P04LogK)) = q11EdgeS000G031082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P04LogY_exact : logCoordinate q11EdgeS000G031082P04LogDown = q11EdgeS000G031082P04LogY := by
  have hBridge1 : q11EdgeS000G031082P04LogDown = N3.frac (753654486295) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((753654486295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345857141481 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082P04LogDown - (1 : Rat)) = N3.frac (-345857141481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((753654486295 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853166114071 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082P04LogDown + (1 : Rat)) = N3.frac (1853166114071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345857141481 : Int) * 1099511627776 * (1853166114071 : Int) = (-345857141481 : Int) * 1099511627776 * (1853166114071 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082P04LogDown - (1 : Rat)) / (q11EdgeS000G031082P04LogDown + (1 : Rat))) = N3.frac (-345857141481) (1853166114071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082P04LogDown = ((q11EdgeS000G031082P04LogDown - (1 : Rat)) / (q11EdgeS000G031082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082P04LogDown = N3.frac (-345857141481) (1853166114071) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt23 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345857141481 : Int) * 1853166114071 = (-345857141481 : Int) * 1853166114071 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082P04LogDown = q11EdgeS000G031082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082P04LogH0 : Rat := ((186090539285476210127006048251202337929502671466380479925328490132045673408359359955755429094975048900230985869236750335065292 : Rat) / 183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385)
def q11EdgeS000G031082P04LogH1 : Rat := ((54699757973377671869024280614292017920919447827335471237563446864903435784841644498207985175299521761 : Rat) / 160655939795977336138535736414794091766431050511892959172270922595904928761648342696179249782212613955)
def q11EdgeS000G031082P04LogH2 : Rat := ((3198476481654970244992329898574872098562714805962120335584721038008690136672 : Rat) / 15593615865825586216885142038534979205055628841903357067933577969184261649585)
def q11EdgeS000G031082P04LogH3 : Rat := ((133347601543818060952943173625849131868185838605591 : Rat) / 908130216958275020069474504105766135033344767731437)
def q11EdgeS000G031082P04LogH4 : Rat := ((38853025570571792483983700 : Rat) / 339988239987760047835111059)
def q11EdgeS000G031082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P04LogP1 : Rat := ((119617162313408450873361 : Rat) / 3434224646341010584193041)
def q11EdgeS000G031082P04LogP2 : Rat := ((14308265519912302978800585521803935363659436321 : Rat) / 11793898921536039221681487066308651104329152827681)
def q11EdgeS000G031082P04LogP3 : Rat := ((1711514119118695502488712299308879077981650465370638060379281414744881 : Rat) / 40502898352793730433467901398792153779365269719229498877749553166712367921)
def q11EdgeS000G031082P04LogP4 : Rat := ((204726462188311285870739108322404163680717842247975144130476868532170446607631895307454015041 : Rat) / 139096051771408949037693278281207005858381861915058839110191274974809462131297266403618398079837761)
def q11EdgeS000G031082P04LogP5 : Rat := ((24488798457429108955650866945437544309532310008749783610066421704458507503936178042589350623269169659889842480222801 : Rat) / 477687089202097796803717880406032195917455641293404525456937052417926924396839554118265845138007159753828458687592385221201)
def q11EdgeS000G031082P04LogP6 : Rat := ((2929280579942644217756550099103248875697516610741964924029463916400570801288468498930846284375555993611730435693380569112598434438315704161 : Rat) / 1640484774976741082035908626421087582850516444545619963735807584109471610085613539354298499669623204635366524836242962787489188251592243826869862241)
theorem q11EdgeS000G031082P04LogH6_exact : hsum (q11EdgeS000G031082P04LogY ^ 2) 6 0 = q11EdgeS000G031082P04LogH6 := by
  have hBridge1 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt2 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge6 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge8 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082P04LogH5_exact : hsum (q11EdgeS000G031082P04LogY ^ 2) 5 1 = q11EdgeS000G031082P04LogH5 := by
  have hBridge1 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt2 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge6 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge8 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119617162313408450873361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3434224646341010584193041 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH6)) = q11EdgeS000G031082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P04LogY ^ 2) 5 0 q11EdgeS000G031082P04LogH6 q11EdgeS000G031082P04LogH5 q11EdgeS000G031082P04LogH6_exact hBridge32
theorem q11EdgeS000G031082P04LogH4_exact : hsum (q11EdgeS000G031082P04LogY ^ 2) 4 2 = q11EdgeS000G031082P04LogH4 := by
  have hBridge1 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt2 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge6 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge8 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P04LogH4 = N3.frac (38853025570571792483983700) (339988239987760047835111059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37776471109751116426123451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119617162313408450873361 : Int) * (1 : Int) * (37776471109751116426123451 : Int) = (119617162313408450873361 : Int) * 3434224646341010584193041 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH5) = N3.frac (119617162313408450873361) (37776471109751116426123451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37776471109751116426123451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339988239987760047835111059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37776471109751116426123451 + (119617162313408450873361 : Int) * 9) * (339988239987760047835111059 : Int) = (38853025570571792483983700 : Int) * 9 * 37776471109751116426123451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH5)) = N3.frac (38853025570571792483983700) (339988239987760047835111059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339988239987760047835111059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339988239987760047835111059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38853025570571792483983700 : Int) * 339988239987760047835111059 = (38853025570571792483983700 : Int) * 339988239987760047835111059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH5)) = q11EdgeS000G031082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P04LogY ^ 2) 4 1 q11EdgeS000G031082P04LogH5 q11EdgeS000G031082P04LogH4 q11EdgeS000G031082P04LogH5_exact hBridge32
theorem q11EdgeS000G031082P04LogH3_exact : hsum (q11EdgeS000G031082P04LogY ^ 2) 3 3 = q11EdgeS000G031082P04LogH3 := by
  have hBridge1 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt2 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge6 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge8 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P04LogH3 = N3.frac (133347601543818060952943173625849131868185838605591) (908130216958275020069474504105766135033344767731437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P04LogH4 = N3.frac (38853025570571792483983700) (339988239987760047835111059) := rfl
  have hInt19 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339988239987760047835111059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129732888136896431438496357729395162147620681104491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119617162313408450873361 : Int) * (38853025570571792483983700 : Int) * (129732888136896431438496357729395162147620681104491 : Int) = (516387629560232787778116556636281388652165357300 : Int) * 3434224646341010584193041 * 339988239987760047835111059 := rfl
  have hBridge23 : ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH4) = N3.frac (516387629560232787778116556636281388652165357300) (129732888136896431438496357729395162147620681104491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129732888136896431438496357729395162147620681104491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (908130216958275020069474504105766135033344767731437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129732888136896431438496357729395162147620681104491 + (516387629560232787778116556636281388652165357300 : Int) * 7) * (908130216958275020069474504105766135033344767731437 : Int) = (133347601543818060952943173625849131868185838605591 : Int) * 7 * 129732888136896431438496357729395162147620681104491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH4)) = N3.frac (133347601543818060952943173625849131868185838605591) (908130216958275020069474504105766135033344767731437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (908130216958275020069474504105766135033344767731437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (908130216958275020069474504105766135033344767731437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133347601543818060952943173625849131868185838605591 : Int) * 908130216958275020069474504105766135033344767731437 = (133347601543818060952943173625849131868185838605591 : Int) * 908130216958275020069474504105766135033344767731437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH4)) = q11EdgeS000G031082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P04LogY ^ 2) 3 2 q11EdgeS000G031082P04LogH4 q11EdgeS000G031082P04LogH3 q11EdgeS000G031082P04LogH4_exact hBridge32
theorem q11EdgeS000G031082P04LogH2_exact : hsum (q11EdgeS000G031082P04LogY ^ 2) 2 4 = q11EdgeS000G031082P04LogH2 := by
  have hBridge1 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt2 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge6 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge8 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P04LogH2 = N3.frac (3198476481654970244992329898574872098562714805962120335584721038008690136672) (15593615865825586216885142038534979205055628841903357067933577969184261649585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P04LogH3 = N3.frac (133347601543818060952943173625849131868185838605591) (908130216958275020069474504105766135033344767731437) := rfl
  have hInt19 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (908130216958275020069474504105766135033344767731437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118723173165117243377028407706995841011125768380671413586715593836852329917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119617162313408450873361 : Int) * (133347601543818060952943173625849131868185838605591 : Int) * (3118723173165117243377028407706995841011125768380671413586715593836852329917 : Int) = (15950661697970600323060298173575251510317807516289784399601088834367561351 : Int) * 3434224646341010584193041 * 908130216958275020069474504105766135033344767731437 := rfl
  have hBridge23 : ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH3) = N3.frac (15950661697970600323060298173575251510317807516289784399601088834367561351) (3118723173165117243377028407706995841011125768380671413586715593836852329917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3118723173165117243377028407706995841011125768380671413586715593836852329917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15593615865825586216885142038534979205055628841903357067933577969184261649585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3118723173165117243377028407706995841011125768380671413586715593836852329917 + (15950661697970600323060298173575251510317807516289784399601088834367561351 : Int) * 5) * (15593615865825586216885142038534979205055628841903357067933577969184261649585 : Int) = (3198476481654970244992329898574872098562714805962120335584721038008690136672 : Int) * 5 * 3118723173165117243377028407706995841011125768380671413586715593836852329917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH3)) = N3.frac (3198476481654970244992329898574872098562714805962120335584721038008690136672) (15593615865825586216885142038534979205055628841903357067933577969184261649585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15593615865825586216885142038534979205055628841903357067933577969184261649585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15593615865825586216885142038534979205055628841903357067933577969184261649585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3198476481654970244992329898574872098562714805962120335584721038008690136672 : Int) * 15593615865825586216885142038534979205055628841903357067933577969184261649585 = (3198476481654970244992329898574872098562714805962120335584721038008690136672 : Int) * 15593615865825586216885142038534979205055628841903357067933577969184261649585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH3)) = q11EdgeS000G031082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P04LogY ^ 2) 2 3 q11EdgeS000G031082P04LogH3 q11EdgeS000G031082P04LogH2 q11EdgeS000G031082P04LogH3_exact hBridge32
theorem q11EdgeS000G031082P04LogH1_exact : hsum (q11EdgeS000G031082P04LogY ^ 2) 1 5 = q11EdgeS000G031082P04LogH1 := by
  have hBridge1 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt2 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge6 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge8 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P04LogH1 = N3.frac (54699757973377671869024280614292017920919447827335471237563446864903435784841644498207985175299521761) (160655939795977336138535736414794091766431050511892959172270922595904928761648342696179249782212613955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P04LogH2 = N3.frac (3198476481654970244992329898574872098562714805962120335584721038008690136672) (15593615865825586216885142038534979205055628841903357067933577969184261649585) := rfl
  have hInt19 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15593615865825586216885142038534979205055628841903357067933577969184261649585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53551979931992445379511912138264697255477016837297653057423640865301642920549447565393083260737537985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119617162313408450873361 : Int) * (3198476481654970244992329898574872098562714805962120335584721038008690136672 : Int) * (53551979931992445379511912138264697255477016837297653057423640865301642920549447565393083260737537985 : Int) = (382592680461742163170789492009106888480810330012606060046601999867264288097398977604967304853994592 : Int) * 3434224646341010584193041 * 15593615865825586216885142038534979205055628841903357067933577969184261649585 := rfl
  have hBridge23 : ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH2) = N3.frac (382592680461742163170789492009106888480810330012606060046601999867264288097398977604967304853994592) (53551979931992445379511912138264697255477016837297653057423640865301642920549447565393083260737537985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53551979931992445379511912138264697255477016837297653057423640865301642920549447565393083260737537985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160655939795977336138535736414794091766431050511892959172270922595904928761648342696179249782212613955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53551979931992445379511912138264697255477016837297653057423640865301642920549447565393083260737537985 + (382592680461742163170789492009106888480810330012606060046601999867264288097398977604967304853994592 : Int) * 3) * (160655939795977336138535736414794091766431050511892959172270922595904928761648342696179249782212613955 : Int) = (54699757973377671869024280614292017920919447827335471237563446864903435784841644498207985175299521761 : Int) * 3 * 53551979931992445379511912138264697255477016837297653057423640865301642920549447565393083260737537985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH2)) = N3.frac (54699757973377671869024280614292017920919447827335471237563446864903435784841644498207985175299521761) (160655939795977336138535736414794091766431050511892959172270922595904928761648342696179249782212613955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160655939795977336138535736414794091766431050511892959172270922595904928761648342696179249782212613955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160655939795977336138535736414794091766431050511892959172270922595904928761648342696179249782212613955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54699757973377671869024280614292017920919447827335471237563446864903435784841644498207985175299521761 : Int) * 160655939795977336138535736414794091766431050511892959172270922595904928761648342696179249782212613955 = (54699757973377671869024280614292017920919447827335471237563446864903435784841644498207985175299521761 : Int) * 160655939795977336138535736414794091766431050511892959172270922595904928761648342696179249782212613955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH2)) = q11EdgeS000G031082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P04LogY ^ 2) 1 4 q11EdgeS000G031082P04LogH2 q11EdgeS000G031082P04LogH1 q11EdgeS000G031082P04LogH2_exact hBridge32
theorem q11EdgeS000G031082P04LogH0_exact : hsum (q11EdgeS000G031082P04LogY ^ 2) 0 6 = q11EdgeS000G031082P04LogH0 := by
  have hBridge1 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt2 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge6 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge8 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P04LogH0 = N3.frac (186090539285476210127006048251202337929502671466380479925328490132045673408359359955755429094975048900230985869236750335065292) (183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P04LogH1 = N3.frac (54699757973377671869024280614292017920919447827335471237563446864903435784841644498207985175299521761) (160655939795977336138535736414794091766431050511892959172270922595904928761648342696179249782212613955) := rfl
  have hInt19 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160655939795977336138535736414794091766431050511892959172270922595904928761648342696179249782212613955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119617162313408450873361 : Int) * (54699757973377671869024280614292017920919447827335471237563446864903435784841644498207985175299521761 : Int) * (183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385 : Int) = (2181009942668558357574664294879942501282249568419737624407724951143807515576131620223078716842292395007029274513682024902907 : Int) * 3434224646341010584193041 * 160655939795977336138535736414794091766431050511892959172270922595904928761648342696179249782212613955 := rfl
  have hBridge23 : ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH1) = N3.frac (2181009942668558357574664294879942501282249568419737624407724951143807515576131620223078716842292395007029274513682024902907) (183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385 + (2181009942668558357574664294879942501282249568419737624407724951143807515576131620223078716842292395007029274513682024902907 : Int) * 1) * (183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385 : Int) = (186090539285476210127006048251202337929502671466380479925328490132045673408359359955755429094975048900230985869236750335065292 : Int) * 1 * 183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH1)) = N3.frac (186090539285476210127006048251202337929502671466380479925328490132045673408359359955755429094975048900230985869236750335065292) (183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186090539285476210127006048251202337929502671466380479925328490132045673408359359955755429094975048900230985869236750335065292 : Int) * 183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385 = (186090539285476210127006048251202337929502671466380479925328490132045673408359359955755429094975048900230985869236750335065292 : Int) * 183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P04LogY ^ 2) * q11EdgeS000G031082P04LogH1)) = q11EdgeS000G031082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P04LogY ^ 2) 0 5 q11EdgeS000G031082P04LogH1 q11EdgeS000G031082P04LogH0 q11EdgeS000G031082P04LogH1_exact hBridge32
theorem q11EdgeS000G031082P04LogP0_exact : (q11EdgeS000G031082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P04LogP0 := by
  have hBridge1 : q11EdgeS000G031082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082P04LogP1_exact : (q11EdgeS000G031082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P04LogP1 := by
  have hBridge1 : q11EdgeS000G031082P04LogP1 = N3.frac (119617162313408450873361) (3434224646341010584193041) := rfl
  have hBridge2 : q11EdgeS000G031082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt4 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge8 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge10 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119617162313408450873361 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1 * 3434224646341010584193041 := rfl
  have hBridge15 : (q11EdgeS000G031082P04LogP0 * (q11EdgeS000G031082P04LogY ^ 2)) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119617162313408450873361 : Int) * 3434224646341010584193041 = (119617162313408450873361 : Int) * 3434224646341010584193041 := rfl
  have hBridge19 : (q11EdgeS000G031082P04LogP0 * (q11EdgeS000G031082P04LogY ^ 2)) = q11EdgeS000G031082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P04LogY ^ 2) 0 q11EdgeS000G031082P04LogP0 q11EdgeS000G031082P04LogP1 q11EdgeS000G031082P04LogP0_exact hBridge19
theorem q11EdgeS000G031082P04LogP2_exact : (q11EdgeS000G031082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P04LogP2 := by
  have hBridge1 : q11EdgeS000G031082P04LogP2 = N3.frac (14308265519912302978800585521803935363659436321) (11793898921536039221681487066308651104329152827681) := rfl
  have hBridge2 : q11EdgeS000G031082P04LogP1 = N3.frac (119617162313408450873361) (3434224646341010584193041) := rfl
  have hBridge3 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt4 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge8 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge10 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge9.trans hBridge8
  have hInt11 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11793898921536039221681487066308651104329152827681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119617162313408450873361 : Int) * (119617162313408450873361 : Int) * (11793898921536039221681487066308651104329152827681 : Int) = (14308265519912302978800585521803935363659436321 : Int) * 3434224646341010584193041 * 3434224646341010584193041 := rfl
  have hBridge15 : (q11EdgeS000G031082P04LogP1 * (q11EdgeS000G031082P04LogY ^ 2)) = N3.frac (14308265519912302978800585521803935363659436321) (11793898921536039221681487066308651104329152827681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11793898921536039221681487066308651104329152827681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11793898921536039221681487066308651104329152827681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14308265519912302978800585521803935363659436321 : Int) * 11793898921536039221681487066308651104329152827681 = (14308265519912302978800585521803935363659436321 : Int) * 11793898921536039221681487066308651104329152827681 := rfl
  have hBridge19 : (q11EdgeS000G031082P04LogP1 * (q11EdgeS000G031082P04LogY ^ 2)) = q11EdgeS000G031082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P04LogY ^ 2) 1 q11EdgeS000G031082P04LogP1 q11EdgeS000G031082P04LogP2 q11EdgeS000G031082P04LogP1_exact hBridge19
theorem q11EdgeS000G031082P04LogP3_exact : (q11EdgeS000G031082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P04LogP3 := by
  have hBridge1 : q11EdgeS000G031082P04LogP3 = N3.frac (1711514119118695502488712299308879077981650465370638060379281414744881) (40502898352793730433467901398792153779365269719229498877749553166712367921) := rfl
  have hBridge2 : q11EdgeS000G031082P04LogP2 = N3.frac (14308265519912302978800585521803935363659436321) (11793898921536039221681487066308651104329152827681) := rfl
  have hBridge3 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt4 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge8 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge10 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge9.trans hBridge8
  have hInt11 : (11793898921536039221681487066308651104329152827681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40502898352793730433467901398792153779365269719229498877749553166712367921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14308265519912302978800585521803935363659436321 : Int) * (119617162313408450873361 : Int) * (40502898352793730433467901398792153779365269719229498877749553166712367921 : Int) = (1711514119118695502488712299308879077981650465370638060379281414744881 : Int) * 11793898921536039221681487066308651104329152827681 * 3434224646341010584193041 := rfl
  have hBridge15 : (q11EdgeS000G031082P04LogP2 * (q11EdgeS000G031082P04LogY ^ 2)) = N3.frac (1711514119118695502488712299308879077981650465370638060379281414744881) (40502898352793730433467901398792153779365269719229498877749553166712367921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40502898352793730433467901398792153779365269719229498877749553166712367921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40502898352793730433467901398792153779365269719229498877749553166712367921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1711514119118695502488712299308879077981650465370638060379281414744881 : Int) * 40502898352793730433467901398792153779365269719229498877749553166712367921 = (1711514119118695502488712299308879077981650465370638060379281414744881 : Int) * 40502898352793730433467901398792153779365269719229498877749553166712367921 := rfl
  have hBridge19 : (q11EdgeS000G031082P04LogP2 * (q11EdgeS000G031082P04LogY ^ 2)) = q11EdgeS000G031082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P04LogY ^ 2) 2 q11EdgeS000G031082P04LogP2 q11EdgeS000G031082P04LogP3 q11EdgeS000G031082P04LogP2_exact hBridge19
theorem q11EdgeS000G031082P04LogP4_exact : (q11EdgeS000G031082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P04LogP4 := by
  have hBridge1 : q11EdgeS000G031082P04LogP4 = N3.frac (204726462188311285870739108322404163680717842247975144130476868532170446607631895307454015041) (139096051771408949037693278281207005858381861915058839110191274974809462131297266403618398079837761) := rfl
  have hBridge2 : q11EdgeS000G031082P04LogP3 = N3.frac (1711514119118695502488712299308879077981650465370638060379281414744881) (40502898352793730433467901398792153779365269719229498877749553166712367921) := rfl
  have hBridge3 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt4 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge8 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge10 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge9.trans hBridge8
  have hInt11 : (40502898352793730433467901398792153779365269719229498877749553166712367921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139096051771408949037693278281207005858381861915058839110191274974809462131297266403618398079837761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1711514119118695502488712299308879077981650465370638060379281414744881 : Int) * (119617162313408450873361 : Int) * (139096051771408949037693278281207005858381861915058839110191274974809462131297266403618398079837761 : Int) = (204726462188311285870739108322404163680717842247975144130476868532170446607631895307454015041 : Int) * 40502898352793730433467901398792153779365269719229498877749553166712367921 * 3434224646341010584193041 := rfl
  have hBridge15 : (q11EdgeS000G031082P04LogP3 * (q11EdgeS000G031082P04LogY ^ 2)) = N3.frac (204726462188311285870739108322404163680717842247975144130476868532170446607631895307454015041) (139096051771408949037693278281207005858381861915058839110191274974809462131297266403618398079837761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139096051771408949037693278281207005858381861915058839110191274974809462131297266403618398079837761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139096051771408949037693278281207005858381861915058839110191274974809462131297266403618398079837761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (204726462188311285870739108322404163680717842247975144130476868532170446607631895307454015041 : Int) * 139096051771408949037693278281207005858381861915058839110191274974809462131297266403618398079837761 = (204726462188311285870739108322404163680717842247975144130476868532170446607631895307454015041 : Int) * 139096051771408949037693278281207005858381861915058839110191274974809462131297266403618398079837761 := rfl
  have hBridge19 : (q11EdgeS000G031082P04LogP3 * (q11EdgeS000G031082P04LogY ^ 2)) = q11EdgeS000G031082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P04LogY ^ 2) 3 q11EdgeS000G031082P04LogP3 q11EdgeS000G031082P04LogP4 q11EdgeS000G031082P04LogP3_exact hBridge19
theorem q11EdgeS000G031082P04LogP5_exact : (q11EdgeS000G031082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P04LogP5 := by
  have hBridge1 : q11EdgeS000G031082P04LogP5 = N3.frac (24488798457429108955650866945437544309532310008749783610066421704458507503936178042589350623269169659889842480222801) (477687089202097796803717880406032195917455641293404525456937052417926924396839554118265845138007159753828458687592385221201) := rfl
  have hBridge2 : q11EdgeS000G031082P04LogP4 = N3.frac (204726462188311285870739108322404163680717842247975144130476868532170446607631895307454015041) (139096051771408949037693278281207005858381861915058839110191274974809462131297266403618398079837761) := rfl
  have hBridge3 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt4 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge8 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge10 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge9.trans hBridge8
  have hInt11 : (139096051771408949037693278281207005858381861915058839110191274974809462131297266403618398079837761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (477687089202097796803717880406032195917455641293404525456937052417926924396839554118265845138007159753828458687592385221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (204726462188311285870739108322404163680717842247975144130476868532170446607631895307454015041 : Int) * (119617162313408450873361 : Int) * (477687089202097796803717880406032195917455641293404525456937052417926924396839554118265845138007159753828458687592385221201 : Int) = (24488798457429108955650866945437544309532310008749783610066421704458507503936178042589350623269169659889842480222801 : Int) * 139096051771408949037693278281207005858381861915058839110191274974809462131297266403618398079837761 * 3434224646341010584193041 := rfl
  have hBridge15 : (q11EdgeS000G031082P04LogP4 * (q11EdgeS000G031082P04LogY ^ 2)) = N3.frac (24488798457429108955650866945437544309532310008749783610066421704458507503936178042589350623269169659889842480222801) (477687089202097796803717880406032195917455641293404525456937052417926924396839554118265845138007159753828458687592385221201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (477687089202097796803717880406032195917455641293404525456937052417926924396839554118265845138007159753828458687592385221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (477687089202097796803717880406032195917455641293404525456937052417926924396839554118265845138007159753828458687592385221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24488798457429108955650866945437544309532310008749783610066421704458507503936178042589350623269169659889842480222801 : Int) * 477687089202097796803717880406032195917455641293404525456937052417926924396839554118265845138007159753828458687592385221201 = (24488798457429108955650866945437544309532310008749783610066421704458507503936178042589350623269169659889842480222801 : Int) * 477687089202097796803717880406032195917455641293404525456937052417926924396839554118265845138007159753828458687592385221201 := rfl
  have hBridge19 : (q11EdgeS000G031082P04LogP4 * (q11EdgeS000G031082P04LogY ^ 2)) = q11EdgeS000G031082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P04LogY ^ 2) 4 q11EdgeS000G031082P04LogP4 q11EdgeS000G031082P04LogP5 q11EdgeS000G031082P04LogP4_exact hBridge19
theorem q11EdgeS000G031082P04LogP6_exact : (q11EdgeS000G031082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P04LogP6 := by
  have hBridge1 : q11EdgeS000G031082P04LogP6 = N3.frac (2929280579942644217756550099103248875697516610741964924029463916400570801288468498930846284375555993611730435693380569112598434438315704161) (1640484774976741082035908626421087582850516444545619963735807584109471610085613539354298499669623204635366524836242962787489188251592243826869862241) := rfl
  have hBridge2 : q11EdgeS000G031082P04LogP5 = N3.frac (24488798457429108955650866945437544309532310008749783610066421704458507503936178042589350623269169659889842480222801) (477687089202097796803717880406032195917455641293404525456937052417926924396839554118265845138007159753828458687592385221201) := rfl
  have hBridge3 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hInt4 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge8 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge10 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge9.trans hBridge8
  have hInt11 : (477687089202097796803717880406032195917455641293404525456937052417926924396839554118265845138007159753828458687592385221201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1640484774976741082035908626421087582850516444545619963735807584109471610085613539354298499669623204635366524836242962787489188251592243826869862241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24488798457429108955650866945437544309532310008749783610066421704458507503936178042589350623269169659889842480222801 : Int) * (119617162313408450873361 : Int) * (1640484774976741082035908626421087582850516444545619963735807584109471610085613539354298499669623204635366524836242962787489188251592243826869862241 : Int) = (2929280579942644217756550099103248875697516610741964924029463916400570801288468498930846284375555993611730435693380569112598434438315704161 : Int) * 477687089202097796803717880406032195917455641293404525456937052417926924396839554118265845138007159753828458687592385221201 * 3434224646341010584193041 := rfl
  have hBridge15 : (q11EdgeS000G031082P04LogP5 * (q11EdgeS000G031082P04LogY ^ 2)) = N3.frac (2929280579942644217756550099103248875697516610741964924029463916400570801288468498930846284375555993611730435693380569112598434438315704161) (1640484774976741082035908626421087582850516444545619963735807584109471610085613539354298499669623204635366524836242962787489188251592243826869862241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1640484774976741082035908626421087582850516444545619963735807584109471610085613539354298499669623204635366524836242962787489188251592243826869862241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1640484774976741082035908626421087582850516444545619963735807584109471610085613539354298499669623204635366524836242962787489188251592243826869862241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2929280579942644217756550099103248875697516610741964924029463916400570801288468498930846284375555993611730435693380569112598434438315704161 : Int) * 1640484774976741082035908626421087582850516444545619963735807584109471610085613539354298499669623204635366524836242962787489188251592243826869862241 = (2929280579942644217756550099103248875697516610741964924029463916400570801288468498930846284375555993611730435693380569112598434438315704161 : Int) * 1640484774976741082035908626421087582850516444545619963735807584109471610085613539354298499669623204635366524836242962787489188251592243826869862241 := rfl
  have hBridge19 : (q11EdgeS000G031082P04LogP5 * (q11EdgeS000G031082P04LogY ^ 2)) = q11EdgeS000G031082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P04LogY ^ 2) 5 q11EdgeS000G031082P04LogP5 q11EdgeS000G031082P04LogP6 q11EdgeS000G031082P04LogP5_exact hBridge19
def q11EdgeS000G031082P04LogPositive : QI := ⟨((554487560543 : Rat) / 549755813888), ((1108975122607 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P04LogPositive_exact : logPos q11EdgeS000G031082P04LogArgument q11EdgeS000G031082P04LogK = q11EdgeS000G031082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082P04LogArgument q11EdgeS000G031082P04LogK q11EdgeS000G031082P04LogDown q11EdgeS000G031082P04LogUp q11EdgeS000G031082P04LogY q11EdgeS000G031082P04LogH0 q11EdgeS000G031082P04LogP6 q11EdgeS000G031082P04LogPositive
    q11EdgeS000G031082P04LogDown_exact q11EdgeS000G031082P04LogUp_exact q11EdgeS000G031082P04LogY_exact q11EdgeS000G031082P04LogH0_exact q11EdgeS000G031082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P04LogDown = N3.frac (753654486295) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P04LogUp = N3.frac (94206810787) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G031082P04LogY = N3.frac (-345857141481) (1853166114071) := rfl
  have hBridge7 : q11EdgeS000G031082P04LogH0 = N3.frac (186090539285476210127006048251202337929502671466380479925328490132045673408359359955755429094975048900230985869236750335065292) (183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385) := rfl
  have hBridge8 : q11EdgeS000G031082P04LogP6 = N3.frac (2929280579942644217756550099103248875697516610741964924029463916400570801288468498930846284375555993611730435693380569112598434438315704161) (1640484774976741082035908626421087582850516444545619963735807584109471610085613539354298499669623204635366524836242962787489188251592243826869862241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (753654486295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753654486294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853166114071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853166114070 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345857141481 : Int) * 1 < (0 : Int) * 1853166114071 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345857141480 rfl
  have hBridge16 : q11EdgeS000G031082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G031082P04LogY) = N3.frac (345857141481) (1853166114071) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345857141481) (1853166114071))
  have hInt18 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345857141481 : Int) * (186090539285476210127006048251202337929502671466380479925328490132045673408359359955755429094975048900230985869236750335065292 : Int) * (340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335 : Int) = (-64360741973932534254355615808958799617641978049315415380511015926999032839948862644308311340734649273652081533356726526119350850616577452 : Int) * 1853166114071 * 183909529342807651769431383956322395428220421897960742300920765180901865892783228335532350378132756505223956594723068310162385 := rfl
  have hBridge22 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogH0) = N3.frac (-64360741973932534254355615808958799617641978049315415380511015926999032839948862644308311340734649273652081533356726526119350850616577452) (340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-64360741973932534254355615808958799617641978049315415380511015926999032839948862644308311340734649273652081533356726526119350850616577452 : Int) * (340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335 : Int) = (-128721483947865068508711231617917599235283956098630830761022031853998065679897725288616622681469298547304163066713453052238701701233154904 : Int) * 1 * 340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogH0)) = N3.frac (-128721483947865068508711231617917599235283956098630830761022031853998065679897725288616622681469298547304163066713453052238701701233154904) (340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1640484774976741082035908626421087582850516444545619963735807584109471610085613539354298499669623204635366524836242962787489188251592243826869862241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3040090795636286130403988614508394116040641820814089711479846480721119992727452134347069981122941111454892217325575880972111197167129385171043960704577061693111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345857141481 : Int) * (2929280579942644217756550099103248875697516610741964924029463916400570801288468498930846284375555993611730435693380569112598434438315704161 : Int) * (3040090795636286130403988614508394116040641820814089711479846480721119992727452134347069981122941111454892217325575880972111197167129385171043960704577061693111 : Int) = (1013112607974768832085873720040016917628870185001731367113997718347136571890383386728537400610339829020609785478839295826752255359071657261355117402441 : Int) * 1853166114071 * 1640484774976741082035908626421087582850516444545619963735807584109471610085613539354298499669623204635366524836242962787489188251592243826869862241 := rfl
  have hBridge32 : ((-q11EdgeS000G031082P04LogY) * q11EdgeS000G031082P04LogP6) = N3.frac (1013112607974768832085873720040016917628870185001731367113997718347136571890383386728537400610339829020609785478839295826752255359071657261355117402441) (3040090795636286130403988614508394116040641820814089711479846480721119992727452134347069981122941111454892217325575880972111197167129385171043960704577061693111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853166114071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345857141481 : Int) * (-345857141481 : Int) * (3434224646341010584193041 : Int) = (119617162313408450873361 : Int) * 1853166114071 * 1853166114071 := rfl
  have hBridge37 : (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) = N3.frac (119617162313408450873361) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G031082P04LogY ^ 2) = (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogY) := pow_two q11EdgeS000G031082P04LogY
  have hBridge39 : (q11EdgeS000G031082P04LogY ^ 2) = N3.frac (119617162313408450873361) (3434224646341010584193041) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3434224646341010584193041 - (119617162313408450873361 : Int) * 1) * (3434224646341010584193041 : Int) = (3314607484027602133319680 : Int) * 1 * 3434224646341010584193041 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G031082P04LogY ^ 2)) = N3.frac (3314607484027602133319680) (3434224646341010584193041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3040090795636286130403988614508394116040641820814089711479846480721119992727452134347069981122941111454892217325575880972111197167129385171043960704577061693111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3434224646341010584193041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2934201673171169628412027448919631356075000774180700138119606870312952805314001203201158565842225065065060290010396913445352765732698346540110053701244451553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3314607484027602133319680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1013112607974768832085873720040016917628870185001731367113997718347136571890383386728537400610339829020609785478839295826752255359071657261355117402441 : Int) * 3434224646341010584193041 * (2934201673171169628412027448919631356075000774180700138119606870312952805314001203201158565842225065065060290010396913445352765732698346540110053701244451553280 : Int) = (1013112607974768832085873720040016917628870185001731367113997718347136571890383386728537400610339829020609785478839295826752255359071657261355117402441 : Int) * 3040090795636286130403988614508394116040641820814089711479846480721119992727452134347069981122941111454892217325575880972111197167129385171043960704577061693111 * (3314607484027602133319680 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G031082P04LogY) * q11EdgeS000G031082P04LogP6) / ((1 : Rat) - (q11EdgeS000G031082P04LogY ^ 2))) = N3.frac (1013112607974768832085873720040016917628870185001731367113997718347136571890383386728537400610339829020609785478839295826752255359071657261355117402441) (2934201673171169628412027448919631356075000774180700138119606870312952805314001203201158565842225065065060290010396913445352765732698346540110053701244451553280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2934201673171169628412027448919631356075000774180700138119606870312952805314001203201158565842225065065060290010396913445352765732698346540110053701244451553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1467100836585584814206013724459815678037500387090350069059803435156476402657000601600579282921112532532530145005198456722676382866349173270055026850622225776640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1013112607974768832085873720040016917628870185001731367113997718347136571890383386728537400610339829020609785478839295826752255359071657261355117402441 : Int) * (1467100836585584814206013724459815678037500387090350069059803435156476402657000601600579282921112532532530145005198456722676382866349173270055026850622225776640 : Int) = (1013112607974768832085873720040016917628870185001731367113997718347136571890383386728537400610339829020609785478839295826752255359071657261355117402441 : Int) * 1 * 2934201673171169628412027448919631356075000774180700138119606870312952805314001203201158565842225065065060290010396913445352765732698346540110053701244451553280 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G031082P04LogY) * q11EdgeS000G031082P04LogP6) / ((1 : Rat) - (q11EdgeS000G031082P04LogY ^ 2)))) = N3.frac (1013112607974768832085873720040016917628870185001731367113997718347136571890383386728537400610339829020609785478839295826752255359071657261355117402441) (1467100836585584814206013724459815678037500387090350069059803435156476402657000601600579282921112532532530145005198456722676382866349173270055026850622225776640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G031082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G031082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G031082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G031082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((94206810787 : Int) * 1099511627776 - (753654486295 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G031082P04LogUp - q11EdgeS000G031082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753654486295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (753654486295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (753654486295 : Int) = (1 : Int) * 1099511627776 * (753654486295 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G031082P04LogUp - q11EdgeS000G031082P04LogDown) / q11EdgeS000G031082P04LogDown) = N3.frac (1) (753654486295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1467100836585584814206013724459815678037500387090350069059803435156476402657000601600579282921112532532530145005198456722676382866349173270055026850622225776640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112966764417090030693863056783405807208887529805956955317604864507048683004589046323244604784925665005004821165400281167646081480708886341794237067497911384801280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-128721483947865068508711231617917599235283956098630830761022031853998065679897725288616622681469298547304163066713453052238701701233154904 : Int) * 1467100836585584814206013724459815678037500387090350069059803435156476402657000601600579282921112532532530145005198456722676382866349173270055026850622225776640 - (1013112607974768832085873720040016917628870185001731367113997718347136571890383386728537400610339829020609785478839295826752255359071657261355117402441 : Int) * 340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335) * (112966764417090030693863056783405807208887529805956955317604864507048683004589046323244604784925665005004821165400281167646081480708886341794237067497911384801280 : Int) = (-42666119482882911760275498889721493152597427760462814041749033934410315226825552328554529940413964777661606942388583924916260885315428916405930959276346559159029 : Int) * 340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335 * 1467100836585584814206013724459815678037500387090350069059803435156476402657000601600579282921112532532530145005198456722676382866349173270055026850622225776640 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P04LogY) * q11EdgeS000G031082P04LogP6) / ((1 : Rat) - (q11EdgeS000G031082P04LogY ^ 2))))) = N3.frac (-42666119482882911760275498889721493152597427760462814041749033934410315226825552328554529940413964777661606942388583924916260885315428916405930959276346559159029) (112966764417090030693863056783405807208887529805956955317604864507048683004589046323244604784925665005004821165400281167646081480708886341794237067497911384801280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G031082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112966764417090030693863056783405807208887529805956955317604864507048683004589046323244604784925665005004821165400281167646081480708886341794237067497911384801280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10773350183209422177683168104496556015862229328723617107162939501480930614909081108402691343777243137836916080989864460720642231055153497867034632444182528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42666119482882911760275498889721493152597427760462814041749033934410315226825552328554529940413964777661606942388583924916260885315428916405930959276346559159029 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 112966764417090030693863056783405807208887529805956955317604864507048683004589046323244604784925665005004821165400281167646081480708886341794237067497911384801280) * (10773350183209422177683168104496556015862229328723617107162939501480930614909081108402691343777243137836916080989864460720642231055153497867034632444182528000000000000000000000 : Int) = (10866076376198587905271853361198050693469038736455684812251792246863789844069630496226513683524493264138041388431385029056485967030002146685668366071116055754271754599418579227 : Int) * 112966764417090030693863056783405807208887529805956955317604864507048683004589046323244604784925665005004821165400281167646081480708886341794237067497911384801280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P04LogY) * q11EdgeS000G031082P04LogP6) / ((1 : Rat) - (q11EdgeS000G031082P04LogY ^ 2))))) + ((q11EdgeS000G031082P04LogK : Rat) * L2.lo)) = N3.frac (10866076376198587905271853361198050693469038736455684812251792246863789844069630496226513683524493264138041388431385029056485967030002146685668366071116055754271754599418579227) (10773350183209422177683168104496556015862229328723617107162939501480930614909081108402691343777243137836916080989864460720642231055153497867034632444182528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1467100836585584814206013724459815678037500387090350069059803435156476402657000601600579282921112532532530145005198456722676382866349173270055026850622225776640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22593352883418006138772611356681161441777505961191391063520972901409736600917809264648920956985133001000964233080056233529216296141777268358847413499582276960256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-128721483947865068508711231617917599235283956098630830761022031853998065679897725288616622681469298547304163066713453052238701701233154904 : Int) * 1467100836585584814206013724459815678037500387090350069059803435156476402657000601600579282921112532532530145005198456722676382866349173270055026850622225776640 + (1013112607974768832085873720040016917628870185001731367113997718347136571890383386728537400610339829020609785478839295826752255359071657261355117402441 : Int) * 340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335) * (22593352883418006138772611356681161441777505961191391063520972901409736600917809264648920956985133001000964233080056233529216296141777268358847413499582276960256 : Int) = (-8533223865372714026432219749699388053286964489123361110296480679770933320273304051487097676843841016733854654642935392235001865599116318221779148205531695836623 : Int) * 340814907832837406462361725071609547527785495259488063289107965735563792159722268377320783083353507825741526054218522324725511569443419335 * 1467100836585584814206013724459815678037500387090350069059803435156476402657000601600579282921112532532530145005198456722676382866349173270055026850622225776640 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P04LogY) * q11EdgeS000G031082P04LogP6) / ((1 : Rat) - (q11EdgeS000G031082P04LogY ^ 2))))) = N3.frac (-8533223865372714026432219749699388053286964489123361110296480679770933320273304051487097676843841016733854654642935392235001865599116318221779148205531695836623) (22593352883418006138772611356681161441777505961191391063520972901409736600917809264648920956985133001000964233080056233529216296141777268358847413499582276960256) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22593352883418006138772611356681161441777505961191391063520972901409736600917809264648920956985133001000964233080056233529216296141777268358847413499582276960256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753654486295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (112966764417090030693863056783405807208887529805956955317604864507048683004589046323244604784925665005004821165400281167646081480708886341794237067497911384801280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8533223865372714026432219749699388053286964489123361110296480679770933320273304051487097676843841016733854654642935392235001865599116318221779148205531695836623 : Int) * 753654486295 + (1 : Int) * 22593352883418006138772611356681161441777505961191391063520972901409736600917809264648920956985133001000964233080056233529216296141777268358847413499582276960256) * (112966764417090030693863056783405807208887529805956955317604864507048683004589046323244604784925665005004821165400281167646081480708886341794237067497911384801280 : Int) = (-42666119326713678150528454560783270873630500524110174244889874578064487078207753146119238953064155841921396065343348713228564479230434253957650519245515598603531 : Int) * 22593352883418006138772611356681161441777505961191391063520972901409736600917809264648920956985133001000964233080056233529216296141777268358847413499582276960256 * 753654486295 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P04LogY) * q11EdgeS000G031082P04LogP6) / ((1 : Rat) - (q11EdgeS000G031082P04LogY ^ 2))))) + ((q11EdgeS000G031082P04LogUp - q11EdgeS000G031082P04LogDown) / q11EdgeS000G031082P04LogDown)) = N3.frac (-42666119326713678150528454560783270873630500524110174244889874578064487078207753146119238953064155841921396065343348713228564479230434253957650519245515598603531) (112966764417090030693863056783405807208887529805956955317604864507048683004589046323244604784925665005004821165400281167646081480708886341794237067497911384801280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G031082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (112966764417090030693863056783405807208887529805956955317604864507048683004589046323244604784925665005004821165400281167646081480708886341794237067497911384801280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10773350183209422177683168104496556015862229328723617107162939501480930614909081108402691343777243137836916080989864460720642231055153497867034632444182528000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42666119326713678150528454560783270873630500524110174244889874578064487078207753146119238953064155841921396065343348713228564479230434253957650519245515598603531 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 112966764417090030693863056783405807208887529805956955317604864507048683004589046323244604784925665005004821165400281167646081480708886341794237067497911384801280) * (10773350183209422177683168104496556015862229328723617107162939501480930614909081108402691343777243137836916080989864460720642231055153497867034632444182528000000000000000000000 : Int) = (10866076391092046615939747520302627027502494904622746752566746472018451219044168241840507171202924491668206115319573061368660387235671094361714032097445929148197085155810850533 : Int) * 112966764417090030693863056783405807208887529805956955317604864507048683004589046323244604784925665005004821165400281167646081480708886341794237067497911384801280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P04LogY) * q11EdgeS000G031082P04LogP6) / ((1 : Rat) - (q11EdgeS000G031082P04LogY ^ 2))))) + ((q11EdgeS000G031082P04LogUp - q11EdgeS000G031082P04LogDown) / q11EdgeS000G031082P04LogDown)) + ((q11EdgeS000G031082P04LogK : Rat) * L2.hi)) = N3.frac (10866076391092046615939747520302627027502494904622746752566746472018451219044168241840507171202924491668206115319573061368660387235671094361714032097445929148197085155810850533) (10773350183209422177683168104496556015862229328723617107162939501480930614909081108402691343777243137836916080989864460720642231055153497867034632444182528000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10773350183209422177683168104496556015862229328723617107162939501480930614909081108402691343777243137836916080989864460720642231055153497867034632444182528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108975121086 : Int) * 10773350183209422177683168104496556015862229328723617107162939501480930614909081108402691343777243137836916080989864460720642231055153497867034632444182528000000000000000000000 ≤ (10866076376198587905271853361198050693469038736455684812251792246863789844069630496226513683524493264138041388431385029056485967030002146685668366071116055754271754599418579227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5899487165796425339084286733510886863214501563847169736074497416613988120994960767901040224008813522095725517691634055585088689722374346820241114302522957066336869055989809152 rfl
  have hInt115 : (10866076376198587905271853361198050693469038736455684812251792246863789844069630496226513683524493264138041388431385029056485967030002146685668366071116055754271754599418579227 : Int) * 1099511627776 < ((1108975121086 : Int)+1) * 10773350183209422177683168104496556015862229328723617107162939501480930614909081108402691343777243137836916080989864460720642231055153497867034632444182528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4873863017412996838598881370985669152647727764876447371088442084866942493914120340501651119768429615741190563298230405135553541332779151046793518141659570933663130944010190847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P04LogY) * q11EdgeS000G031082P04LogP6) / ((1 : Rat) - (q11EdgeS000G031082P04LogY ^ 2))))) + ((q11EdgeS000G031082P04LogK : Rat) * L2.lo))) = N3.frac (1108975121086) 1099511627776 := root129_rdn_cert (1108975121086 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10773350183209422177683168104496556015862229328723617107162939501480930614909081108402691343777243137836916080989864460720642231055153497867034632444182528000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108975122607 : Int)-1) * 10773350183209422177683168104496556015862229328723617107162939501480930614909081108402691343777243137836916080989864460720642231055153497867034632444182528000000000000000000000 < (10866076391092046615939747520302627027502494904622746752566746472018451219044168241840507171202924491668206115319573061368660387235671094361714032097445929148197085155810850533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5938238868577238279824223542717841857139790207061445063136988917927760692387060196985515910360487012233380967819035502572986848155000164447620569635914267324074854701867204607 rfl
  have hInt119 : (10866076391092046615939747520302627027502494904622746752566746472018451219044168241840507171202924491668206115319573061368660387235671094361714032097445929148197085155810850533 : Int) * 1099511627776 ≤ (1108975122607 : Int) * 10773350183209422177683168104496556015862229328723617107162939501480930614909081108402691343777243137836916080989864460720642231055153497867034632444182528000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4835111314632183897858944561778714158722439121662172044025950583553169922522020911417175433416756125603535113170828958147655382900153333419414062808268260675925145298132795392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P04LogY) * q11EdgeS000G031082P04LogP6) / ((1 : Rat) - (q11EdgeS000G031082P04LogY ^ 2))))) + ((q11EdgeS000G031082P04LogUp - q11EdgeS000G031082P04LogDown) / q11EdgeS000G031082P04LogDown)) + ((q11EdgeS000G031082P04LogK : Rat) * L2.hi))) = N3.frac (1108975122607) 1099511627776 := root129_rup_cert (1108975122607 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G031082P04LogPositive.lo = N3.frac (554487560543) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G031082P04LogPositive.hi = N3.frac (1108975122607) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108975121086 : Int) * 549755813888 = (554487560543 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P04LogY) * q11EdgeS000G031082P04LogP6) / ((1 : Rat) - (q11EdgeS000G031082P04LogY ^ 2))))) + ((q11EdgeS000G031082P04LogK : Rat) * L2.lo))) = q11EdgeS000G031082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108975122607 : Int) * 1099511627776 = (1108975122607 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G031082P04LogY * q11EdgeS000G031082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P04LogY) * q11EdgeS000G031082P04LogP6) / ((1 : Rat) - (q11EdgeS000G031082P04LogY ^ 2))))) + ((q11EdgeS000G031082P04LogUp - q11EdgeS000G031082P04LogDown) / q11EdgeS000G031082P04LogDown)) + ((q11EdgeS000G031082P04LogK : Rat) * L2.hi))) = q11EdgeS000G031082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G031082P04LogValue : QI := ⟨((554487560543 : Rat) / 549755813888), ((1108975122607 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P04LogValue_exact : logI q11EdgeS000G031082P04LogArgument = q11EdgeS000G031082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082P04LogArgument q11EdgeS000G031082P04LogK q11EdgeS000G031082P04LogPositive q11EdgeS000G031082P04LogValue q11EdgeS000G031082P04LogK_exact q11EdgeS000G031082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P04LogArgument = N3.frac (68624551642367736986161523035189657283259401) (25029205641900528618149519113985010025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt7 : (0 : Int) * 25029205641900528618149519113985010025000000 < (68624551642367736986161523035189657283259401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68624551642367736986161523035189657283259400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P04LogPositive.lo = N3.frac (554487560543) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G031082P04LogPositive.hi = N3.frac (1108975122607) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G031082P04LogValue.lo = N3.frac (554487560543) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G031082P04LogValue.hi = N3.frac (1108975122607) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (554487560543 : Int) * 549755813888 = (554487560543 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G031082P04LogPositive.lo = q11EdgeS000G031082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1108975122607 : Int) * 1099511627776 = (1108975122607 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G031082P04LogPositive.hi = q11EdgeS000G031082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082P04AtanMagnitude : Rat := ((8279371675511095415299 : Rat) / 276688093550000000000)
def q11EdgeS000G031082P04AtanReduced : Rat := ((276688093550000000000 : Rat) / 8279371675511095415299)
def q11EdgeS000G031082P04AtanRatio : Rat := ((276688093550000000000 : Rat) / 8279371675511095415299)
def q11EdgeS000G031082P04AtanDown : Rat := ((36744548747 : Rat) / 1099511627776)
def q11EdgeS000G031082P04AtanUp : Rat := ((9186137187 : Rat) / 274877906944)
def q11EdgeS000G031082P04AtanIndex : Nat := 0
theorem q11EdgeS000G031082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082P04AtanArgument = q11EdgeS000G031082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082P04AtanArgument = N3.frac (8279371675511095415299) (276688093550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (0 : Int) * 276688093550000000000 ≤ (8279371675511095415299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8279371675511095415299 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082P04AtanMagnitude = N3.frac (8279371675511095415299) (276688093550000000000) := rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8279371675511095415299 : Int) * 276688093550000000000 = (8279371675511095415299 : Int) * 276688093550000000000 := rfl
  have hBridge11 : q11EdgeS000G031082P04AtanArgument = q11EdgeS000G031082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082P04AtanMagnitude = q11EdgeS000G031082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G031082P04AtanMagnitude = N3.frac (8279371675511095415299) (276688093550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (1 : Int) * 276688093550000000000 < (8279371675511095415299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8002683581961095415298 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8279371675511095415299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8279371675511095415299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 276688093550000000000 * (8279371675511095415299 : Int) = (276688093550000000000 : Int) * 1 * (8279371675511095415299 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082P04AtanMagnitude) = N3.frac (276688093550000000000) (8279371675511095415299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082P04AtanReduced = N3.frac (276688093550000000000) (8279371675511095415299) := rfl
  have hInt14 : (8279371675511095415299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8279371675511095415299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (276688093550000000000 : Int) * 8279371675511095415299 = (276688093550000000000 : Int) * 8279371675511095415299 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082P04AtanMagnitude) = q11EdgeS000G031082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082P04AtanIndex_exact : atIdx q11EdgeS000G031082P04AtanReduced = q11EdgeS000G031082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G031082P04AtanReduced = N3.frac (276688093550000000000) (8279371675511095415299) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8279371675511095415299 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8279371675511095415298 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (276688093550000000000 : Int) * 8 < (1 : Int) * 8279371675511095415299 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6065866927111095415298 rfl
  have hBridge13 : q11EdgeS000G031082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082P04AtanIndex]
theorem q11EdgeS000G031082P04AtanRatio_exact : (q11EdgeS000G031082P04AtanReduced - (q11EdgeS000G031082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082P04AtanReduced * ((q11EdgeS000G031082P04AtanIndex : Rat) / 4)) = q11EdgeS000G031082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G031082P04AtanReduced = N3.frac (276688093550000000000) (8279371675511095415299) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8279371675511095415299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8279371675511095415299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((276688093550000000000 : Int) * 1 - (0 : Int) * 8279371675511095415299) * (8279371675511095415299 : Int) = (276688093550000000000 : Int) * 8279371675511095415299 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082P04AtanReduced - ((q11EdgeS000G031082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (276688093550000000000) (8279371675511095415299) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8279371675511095415299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276688093550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8279371675511095415299 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082P04AtanReduced * ((q11EdgeS000G031082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082P04AtanReduced * ((q11EdgeS000G031082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8279371675511095415299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8279371675511095415299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (276688093550000000000 : Int) * 1 * (8279371675511095415299 : Int) = (276688093550000000000 : Int) * 8279371675511095415299 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P04AtanReduced - ((q11EdgeS000G031082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P04AtanReduced * ((q11EdgeS000G031082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (276688093550000000000) (8279371675511095415299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082P04AtanRatio = N3.frac (276688093550000000000) (8279371675511095415299) := rfl
  have hInt35 : (8279371675511095415299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8279371675511095415299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (276688093550000000000 : Int) * 8279371675511095415299 = (276688093550000000000 : Int) * 8279371675511095415299 := rfl
  have hBridge38 : ((q11EdgeS000G031082P04AtanReduced - ((q11EdgeS000G031082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P04AtanReduced * ((q11EdgeS000G031082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082P04AtanDown_exact : rdn q11EdgeS000G031082P04AtanRatio = q11EdgeS000G031082P04AtanDown := by
  have hBridge1 : q11EdgeS000G031082P04AtanRatio = N3.frac (276688093550000000000) (8279371675511095415299) := rfl
  have hInt2 : 0 < (8279371675511095415299 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36744548747 : Int) * 8279371675511095415299 ≤ (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50154817977684919647 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 < ((36744548747 : Int)+1) * 8279371675511095415299 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8229216857533410495651 rfl
  have hBridge5 : (rdn q11EdgeS000G031082P04AtanRatio) = N3.frac (36744548747) 1099511627776 := root129_rdn_cert (36744548747 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36744548747 : Int) * 1099511627776 = (36744548747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082P04AtanRatio) = q11EdgeS000G031082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082P04AtanUp_exact : rup q11EdgeS000G031082P04AtanRatio = q11EdgeS000G031082P04AtanUp := by
  have hBridge1 : q11EdgeS000G031082P04AtanRatio = N3.frac (276688093550000000000) (8279371675511095415299) := rfl
  have hInt2 : 0 < (8279371675511095415299 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36744548748 : Int)-1) * 8279371675511095415299 < (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50154817977684919646 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 ≤ (36744548748 : Int) * 8279371675511095415299 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8229216857533410495652 rfl
  have hBridge5 : (rup q11EdgeS000G031082P04AtanRatio) = N3.frac (36744548748) 1099511627776 := root129_rup_cert (36744548748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P04AtanUp = N3.frac (9186137187) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36744548748 : Int) * 274877906944 = (9186137187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082P04AtanRatio) = q11EdgeS000G031082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082P04AtanH0 : Rat := ((8944167120730464065167484919930618709412806309289979714802198522079209787009897647073996055841450727059950593053645603134973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G031082P04AtanH1 : Rat := ((2465413172175660558364884807674498212299255748010993350085938027897674097275093106993230957062044763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G031082P04AtanH2 : Rat := ((1223449098009881260667160330010885533459436110720187889592946613815407465613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G031082P04AtanH3 : Rat := ((144563094034492526940652872887656949422649395519759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G031082P04AtanH4 : Rat := ((13286032558997334988337855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G031082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P04AtanP1 : Rat := ((1350161862620659270009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G031082P04AtanP2 : Rat := ((1822937055275287995711042322964104766860081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G031082P04AtanP3 : Rat := ((2461260089990702544874985246689277302258287738140397008502610729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G031082P04AtanP4 : Rat := ((3323099507495738401432463726991690885226198211926808557143609288178495139231831326561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G031082P04AtanP5 : Rat := ((4486722220714241631632531112794062560834466403429241634287382994341418688523575539947313064741568352409049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G031082P04AtanP6 : Rat := ((6057801230581041189524556896702047373084494742387465142036804873768422594405534282845392129998669820572364153333215208905911441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G031082P04AtanH6_exact : hsum (-q11EdgeS000G031082P04AtanDown ^ 2) 6 0 = q11EdgeS000G031082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36744548747 : Int) * (36744548747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04AtanDown ^ 2) = (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) := pow_two q11EdgeS000G031082P04AtanDown
  have hBridge8 : (q11EdgeS000G031082P04AtanDown ^ 2) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P04AtanDown ^ 2)) = N3.frac (-1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082P04AtanH5_exact : hsum (-q11EdgeS000G031082P04AtanDown ^ 2) 5 1 = q11EdgeS000G031082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36744548747 : Int) * (36744548747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04AtanDown ^ 2) = (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) := pow_two q11EdgeS000G031082P04AtanDown
  have hBridge8 : (q11EdgeS000G031082P04AtanDown ^ 2) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P04AtanDown ^ 2)) = N3.frac (-1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1350161862620659270009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH6)) = q11EdgeS000G031082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P04AtanDown ^ 2) 5 0 q11EdgeS000G031082P04AtanH6 q11EdgeS000G031082P04AtanH5 q11EdgeS000G031082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ad76bf43dec39ae5 : q11EdgeS000G031082P04AtanH4 = N3.frac (13286032558997334988337855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanH4_exact : hsum (-q11EdgeS000G031082P04AtanDown ^ 2) 4 2 = q11EdgeS000G031082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36744548747 : Int) * (36744548747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04AtanDown ^ 2) = (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) := pow_two q11EdgeS000G031082P04AtanDown
  have hBridge8 : (q11EdgeS000G031082P04AtanDown ^ 2) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P04AtanDown ^ 2)) = N3.frac (-1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P04AtanH4 = N3.frac (13286032558997334988337855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad76bf43dec39ae5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1350161862620659270009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1350161862620659270009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH5) = N3.frac (-1350161862620659270009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1350161862620659270009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13286032558997334988337855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH5)) = N3.frac (13286032558997334988337855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13286032558997334988337855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13286032558997334988337855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH5)) = q11EdgeS000G031082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P04AtanDown ^ 2) 4 1 q11EdgeS000G031082P04AtanH5 q11EdgeS000G031082P04AtanH4 q11EdgeS000G031082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8a69fd406a82b861 : q11EdgeS000G031082P04AtanH3 = N3.frac (144563094034492526940652872887656949422649395519759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanH3_exact : hsum (-q11EdgeS000G031082P04AtanDown ^ 2) 3 3 = q11EdgeS000G031082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36744548747 : Int) * (36744548747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04AtanDown ^ 2) = (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) := pow_two q11EdgeS000G031082P04AtanDown
  have hBridge8 : (q11EdgeS000G031082P04AtanDown ^ 2) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P04AtanDown ^ 2)) = N3.frac (-1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P04AtanH3 = N3.frac (144563094034492526940652872887656949422649395519759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a69fd406a82b861
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P04AtanH4 = N3.frac (13286032558997334988337855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad76bf43dec39ae5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1350161862620659270009 : Int) * (13286032558997334988337855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-17938294466694565930275078750724217612560890695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH4) = N3.frac (-17938294466694565930275078750724217612560890695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-17938294466694565930275078750724217612560890695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144563094034492526940652872887656949422649395519759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH4)) = N3.frac (144563094034492526940652872887656949422649395519759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144563094034492526940652872887656949422649395519759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144563094034492526940652872887656949422649395519759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH4)) = q11EdgeS000G031082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P04AtanDown ^ 2) 3 2 q11EdgeS000G031082P04AtanH4 q11EdgeS000G031082P04AtanH3 q11EdgeS000G031082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_34d7ab9eec0c0484 : q11EdgeS000G031082P04AtanH2 = N3.frac (1223449098009881260667160330010885533459436110720187889592946613815407465613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanH2_exact : hsum (-q11EdgeS000G031082P04AtanDown ^ 2) 2 4 = q11EdgeS000G031082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36744548747 : Int) * (36744548747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04AtanDown ^ 2) = (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) := pow_two q11EdgeS000G031082P04AtanDown
  have hBridge8 : (q11EdgeS000G031082P04AtanDown ^ 2) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P04AtanDown ^ 2)) = N3.frac (-1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P04AtanH2 = N3.frac (1223449098009881260667160330010885533459436110720187889592946613815407465613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_34d7ab9eec0c0484
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P04AtanH3 = N3.frac (144563094034492526940652872887656949422649395519759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a69fd406a82b861
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1350161862620659270009 : Int) * (144563094034492526940652872887656949422649395519759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-195183576307815946812967600791399601802045962923209677065296736075607831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH3) = N3.frac (-195183576307815946812967600791399601802045962923209677065296736075607831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-195183576307815946812967600791399601802045962923209677065296736075607831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223449098009881260667160330010885533459436110720187889592946613815407465613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH3)) = N3.frac (1223449098009881260667160330010885533459436110720187889592946613815407465613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223449098009881260667160330010885533459436110720187889592946613815407465613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223449098009881260667160330010885533459436110720187889592946613815407465613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH3)) = q11EdgeS000G031082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P04AtanDown ^ 2) 2 3 q11EdgeS000G031082P04AtanH3 q11EdgeS000G031082P04AtanH2 q11EdgeS000G031082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f819e9407822b664 : q11EdgeS000G031082P04AtanH1 = N3.frac (2465413172175660558364884807674498212299255748010993350085938027897674097275093106993230957062044763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanH1_exact : hsum (-q11EdgeS000G031082P04AtanDown ^ 2) 1 5 = q11EdgeS000G031082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36744548747 : Int) * (36744548747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04AtanDown ^ 2) = (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) := pow_two q11EdgeS000G031082P04AtanDown
  have hBridge8 : (q11EdgeS000G031082P04AtanDown ^ 2) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P04AtanDown ^ 2)) = N3.frac (-1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P04AtanH1 = N3.frac (2465413172175660558364884807674498212299255748010993350085938027897674097275093106993230957062044763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f819e9407822b664
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P04AtanH2 = N3.frac (1223449098009881260667160330010885533459436110720187889592946613815407465613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_34d7ab9eec0c0484
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1350161862620659270009 : Int) * (1223449098009881260667160330010885533459436110720187889592946613815407465613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1651854312990586801365262951334480066867975310940599202895029136989686001546728283290253349700517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH2) = N3.frac (-1651854312990586801365262951334480066867975310940599202895029136989686001546728283290253349700517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1651854312990586801365262951334480066867975310940599202895029136989686001546728283290253349700517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465413172175660558364884807674498212299255748010993350085938027897674097275093106993230957062044763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH2)) = N3.frac (2465413172175660558364884807674498212299255748010993350085938027897674097275093106993230957062044763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465413172175660558364884807674498212299255748010993350085938027897674097275093106993230957062044763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465413172175660558364884807674498212299255748010993350085938027897674097275093106993230957062044763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH2)) = q11EdgeS000G031082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P04AtanDown ^ 2) 1 4 q11EdgeS000G031082P04AtanH2 q11EdgeS000G031082P04AtanH1 q11EdgeS000G031082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3603f51e9a435896 : q11EdgeS000G031082P04AtanH0 = N3.frac (8944167120730464065167484919930618709412806309289979714802198522079209787009897647073996055841450727059950593053645603134973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanH0_exact : hsum (-q11EdgeS000G031082P04AtanDown ^ 2) 0 6 = q11EdgeS000G031082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (36744548747 : Int) * (36744548747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P04AtanDown ^ 2) = (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) := pow_two q11EdgeS000G031082P04AtanDown
  have hBridge8 : (q11EdgeS000G031082P04AtanDown ^ 2) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P04AtanDown ^ 2)) = N3.frac (-1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P04AtanH0 = N3.frac (8944167120730464065167484919930618709412806309289979714802198522079209787009897647073996055841450727059950593053645603134973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3603f51e9a435896
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P04AtanH1 = N3.frac (2465413172175660558364884807674498212299255748010993350085938027897674097275093106993230957062044763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f819e9407822b664
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1350161862620659270009 : Int) * (2465413172175660558364884807674498212299255748010993350085938027897674097275093106993230957062044763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3328706840674197990275011059817435139624262863279757156036148334134223278457092317725093274226858865453897831924461412867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH1) = N3.frac (-3328706840674197990275011059817435139624262863279757156036148334134223278457092317725093274226858865453897831924461412867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3328706840674197990275011059817435139624262863279757156036148334134223278457092317725093274226858865453897831924461412867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944167120730464065167484919930618709412806309289979714802198522079209787009897647073996055841450727059950593053645603134973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH1)) = N3.frac (8944167120730464065167484919930618709412806309289979714802198522079209787009897647073996055841450727059950593053645603134973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944167120730464065167484919930618709412806309289979714802198522079209787009897647073996055841450727059950593053645603134973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944167120730464065167484919930618709412806309289979714802198522079209787009897647073996055841450727059950593053645603134973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P04AtanDown ^ 2)) * q11EdgeS000G031082P04AtanH1)) = q11EdgeS000G031082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P04AtanDown ^ 2) 0 5 q11EdgeS000G031082P04AtanH1 q11EdgeS000G031082P04AtanH0 q11EdgeS000G031082P04AtanH1_exact hBridge33
theorem q11EdgeS000G031082P04AtanP0_exact : (q11EdgeS000G031082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G031082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3456a187eb4be91d : q11EdgeS000G031082P04AtanP1 = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanP1_exact : (q11EdgeS000G031082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G031082P04AtanP1 = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3456a187eb4be91d
  have hBridge2 : q11EdgeS000G031082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36744548747 : Int) * (36744548747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P04AtanDown ^ 2) = (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) := pow_two q11EdgeS000G031082P04AtanDown
  have hBridge10 : (q11EdgeS000G031082P04AtanDown ^ 2) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1350161862620659270009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P04AtanP0 * (q11EdgeS000G031082P04AtanDown ^ 2)) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1350161862620659270009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1350161862620659270009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P04AtanP0 * (q11EdgeS000G031082P04AtanDown ^ 2)) = q11EdgeS000G031082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P04AtanDown ^ 2) 0 q11EdgeS000G031082P04AtanP0 q11EdgeS000G031082P04AtanP1 q11EdgeS000G031082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b11d8f97903470d4 : q11EdgeS000G031082P04AtanP2 = N3.frac (1822937055275287995711042322964104766860081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanP2_exact : (q11EdgeS000G031082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G031082P04AtanP2 = N3.frac (1822937055275287995711042322964104766860081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b11d8f97903470d4
  have hBridge2 : q11EdgeS000G031082P04AtanP1 = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3456a187eb4be91d
  have hBridge3 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36744548747 : Int) * (36744548747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P04AtanDown ^ 2) = (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) := pow_two q11EdgeS000G031082P04AtanDown
  have hBridge10 : (q11EdgeS000G031082P04AtanDown ^ 2) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1350161862620659270009 : Int) * (1350161862620659270009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1822937055275287995711042322964104766860081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P04AtanP1 * (q11EdgeS000G031082P04AtanDown ^ 2)) = N3.frac (1822937055275287995711042322964104766860081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1822937055275287995711042322964104766860081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1822937055275287995711042322964104766860081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P04AtanP1 * (q11EdgeS000G031082P04AtanDown ^ 2)) = q11EdgeS000G031082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P04AtanDown ^ 2) 1 q11EdgeS000G031082P04AtanP1 q11EdgeS000G031082P04AtanP2 q11EdgeS000G031082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_37284d4c4d56ef62 : q11EdgeS000G031082P04AtanP3 = N3.frac (2461260089990702544874985246689277302258287738140397008502610729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanP3_exact : (q11EdgeS000G031082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G031082P04AtanP3 = N3.frac (2461260089990702544874985246689277302258287738140397008502610729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37284d4c4d56ef62
  have hBridge2 : q11EdgeS000G031082P04AtanP2 = N3.frac (1822937055275287995711042322964104766860081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b11d8f97903470d4
  have hBridge3 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36744548747 : Int) * (36744548747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P04AtanDown ^ 2) = (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) := pow_two q11EdgeS000G031082P04AtanDown
  have hBridge10 : (q11EdgeS000G031082P04AtanDown ^ 2) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1822937055275287995711042322964104766860081 : Int) * (1350161862620659270009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2461260089990702544874985246689277302258287738140397008502610729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P04AtanP2 * (q11EdgeS000G031082P04AtanDown ^ 2)) = N3.frac (2461260089990702544874985246689277302258287738140397008502610729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2461260089990702544874985246689277302258287738140397008502610729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2461260089990702544874985246689277302258287738140397008502610729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P04AtanP2 * (q11EdgeS000G031082P04AtanDown ^ 2)) = q11EdgeS000G031082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P04AtanDown ^ 2) 2 q11EdgeS000G031082P04AtanP2 q11EdgeS000G031082P04AtanP3 q11EdgeS000G031082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d23c93c524922609 : q11EdgeS000G031082P04AtanP4 = N3.frac (3323099507495738401432463726991690885226198211926808557143609288178495139231831326561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanP4_exact : (q11EdgeS000G031082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G031082P04AtanP4 = N3.frac (3323099507495738401432463726991690885226198211926808557143609288178495139231831326561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d23c93c524922609
  have hBridge2 : q11EdgeS000G031082P04AtanP3 = N3.frac (2461260089990702544874985246689277302258287738140397008502610729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37284d4c4d56ef62
  have hBridge3 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36744548747 : Int) * (36744548747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P04AtanDown ^ 2) = (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) := pow_two q11EdgeS000G031082P04AtanDown
  have hBridge10 : (q11EdgeS000G031082P04AtanDown ^ 2) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2461260089990702544874985246689277302258287738140397008502610729 : Int) * (1350161862620659270009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3323099507495738401432463726991690885226198211926808557143609288178495139231831326561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P04AtanP3 * (q11EdgeS000G031082P04AtanDown ^ 2)) = N3.frac (3323099507495738401432463726991690885226198211926808557143609288178495139231831326561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3323099507495738401432463726991690885226198211926808557143609288178495139231831326561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3323099507495738401432463726991690885226198211926808557143609288178495139231831326561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P04AtanP3 * (q11EdgeS000G031082P04AtanDown ^ 2)) = q11EdgeS000G031082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P04AtanDown ^ 2) 3 q11EdgeS000G031082P04AtanP3 q11EdgeS000G031082P04AtanP4 q11EdgeS000G031082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3cf228ab2b53715b : q11EdgeS000G031082P04AtanP5 = N3.frac (4486722220714241631632531112794062560834466403429241634287382994341418688523575539947313064741568352409049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanP5_exact : (q11EdgeS000G031082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G031082P04AtanP5 = N3.frac (4486722220714241631632531112794062560834466403429241634287382994341418688523575539947313064741568352409049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3cf228ab2b53715b
  have hBridge2 : q11EdgeS000G031082P04AtanP4 = N3.frac (3323099507495738401432463726991690885226198211926808557143609288178495139231831326561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d23c93c524922609
  have hBridge3 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36744548747 : Int) * (36744548747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P04AtanDown ^ 2) = (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) := pow_two q11EdgeS000G031082P04AtanDown
  have hBridge10 : (q11EdgeS000G031082P04AtanDown ^ 2) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3323099507495738401432463726991690885226198211926808557143609288178495139231831326561 : Int) * (1350161862620659270009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4486722220714241631632531112794062560834466403429241634287382994341418688523575539947313064741568352409049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P04AtanP4 * (q11EdgeS000G031082P04AtanDown ^ 2)) = N3.frac (4486722220714241631632531112794062560834466403429241634287382994341418688523575539947313064741568352409049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4486722220714241631632531112794062560834466403429241634287382994341418688523575539947313064741568352409049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4486722220714241631632531112794062560834466403429241634287382994341418688523575539947313064741568352409049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P04AtanP4 * (q11EdgeS000G031082P04AtanDown ^ 2)) = q11EdgeS000G031082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P04AtanDown ^ 2) 4 q11EdgeS000G031082P04AtanP4 q11EdgeS000G031082P04AtanP5 q11EdgeS000G031082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_281ee8f251e3ad38 : q11EdgeS000G031082P04AtanP6 = N3.frac (6057801230581041189524556896702047373084494742387465142036804873768422594405534282845392129998669820572364153333215208905911441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanP6_exact : (q11EdgeS000G031082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G031082P04AtanP6 = N3.frac (6057801230581041189524556896702047373084494742387465142036804873768422594405534282845392129998669820572364153333215208905911441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_281ee8f251e3ad38
  have hBridge2 : q11EdgeS000G031082P04AtanP5 = N3.frac (4486722220714241631632531112794062560834466403429241634287382994341418688523575539947313064741568352409049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3cf228ab2b53715b
  have hBridge3 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (36744548747 : Int) * (36744548747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1350161862620659270009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P04AtanDown ^ 2) = (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanDown) := pow_two q11EdgeS000G031082P04AtanDown
  have hBridge10 : (q11EdgeS000G031082P04AtanDown ^ 2) = N3.frac (1350161862620659270009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4486722220714241631632531112794062560834466403429241634287382994341418688523575539947313064741568352409049 : Int) * (1350161862620659270009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6057801230581041189524556896702047373084494742387465142036804873768422594405534282845392129998669820572364153333215208905911441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P04AtanP5 * (q11EdgeS000G031082P04AtanDown ^ 2)) = N3.frac (6057801230581041189524556896702047373084494742387465142036804873768422594405534282845392129998669820572364153333215208905911441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6057801230581041189524556896702047373084494742387465142036804873768422594405534282845392129998669820572364153333215208905911441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6057801230581041189524556896702047373084494742387465142036804873768422594405534282845392129998669820572364153333215208905911441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P04AtanP5 * (q11EdgeS000G031082P04AtanDown ^ 2)) = q11EdgeS000G031082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P04AtanDown ^ 2) 5 q11EdgeS000G031082P04AtanP5 q11EdgeS000G031082P04AtanP6 q11EdgeS000G031082P04AtanP5_exact hBridge19
def q11EdgeS000G031082P04AtanSeries : QI := ⟨((5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773 : Rat) / (45045 * 2 ^ 520)), ((5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G031082P04AtanShifted : QI := ⟨((5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773 : Rat) / (45045 * 2 ^ 520)), ((5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G031082P04AtanPositive : QI := ⟨((4533758790463661320749604996102063431627800929459163686503599398492995383366126928004504315051106616231494798897627281169313685108656281792511840700188071391128262175188968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4533758790466343418485288489197421772916240815747329578533069709505486269039077063221220765825719808841364005678659687120933689004264981858523695776856739499274424070195780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G031082P04AtanValue : QI := ⟨((1690377947381 : Rat) / 1099511627776), ((1690377947383 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bd2f63ccdec6674a : q11EdgeS000G031082P04AtanSeries.lo = N3.frac (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01f8f91727fa1a02 : q11EdgeS000G031082P04AtanSeries.hi = N3.frac (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanSeries_exact : atser q11EdgeS000G031082P04AtanRatio = q11EdgeS000G031082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082P04AtanRatio q11EdgeS000G031082P04AtanDown q11EdgeS000G031082P04AtanUp q11EdgeS000G031082P04AtanH0 q11EdgeS000G031082P04AtanP6 q11EdgeS000G031082P04AtanSeries
    q11EdgeS000G031082P04AtanDown_exact q11EdgeS000G031082P04AtanUp_exact q11EdgeS000G031082P04AtanH0_exact q11EdgeS000G031082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P04AtanDown = N3.frac (36744548747) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P04AtanUp = N3.frac (9186137187) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G031082P04AtanH0 = N3.frac (8944167120730464065167484919930618709412806309289979714802198522079209787009897647073996055841450727059950593053645603134973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3603f51e9a435896
  have hBridge7 : q11EdgeS000G031082P04AtanP6 = N3.frac (6057801230581041189524556896702047373084494742387465142036804873768422594405534282845392129998669820572364153333215208905911441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_281ee8f251e3ad38
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (36744548747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36744548747 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (36744548747 : Int) * (8944167120730464065167484919930618709412806309289979714802198522079209787009897647073996055841450727059950593053645603134973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (328649384768995171090478434359778011025889089177774818589190541057310879814024671464391049989951920343652946557871240450455231419028831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanH0) = N3.frac (328649384768995171090478434359778011025889089177774818589190541057310879814024671464391049989951920343652946557871240450455231419028831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (36744548747 : Int) * (6057801230581041189524556896702047373084494742387465142036804873768422594405534282845392129998669820572364153333215208905911441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (222591172616721655122499946644443423235006512811521420073334655552310985609430363942592196985066284267178978073187708777885051480289514427 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanP6) = N3.frac (222591172616721655122499946644443423235006512811521420073334655552310985609430363942592196985066284267178978073187708777885051480289514427) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (222591172616721655122499946644443423235006512811521420073334655552310985609430363942592196985066284267178978073187708777885051480289514427 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (222591172616721655122499946644443423235006512811521420073334655552310985609430363942592196985066284267178978073187708777885051480289514427 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanP6) / (13 : Rat)) = N3.frac (222591172616721655122499946644443423235006512811521420073334655552310985609430363942592196985066284267178978073187708777885051480289514427) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((328649384768995171090478434359778011025889089177774818589190541057310879814024671464391049989951920343652946557871240450455231419028831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (222591172616721655122499946644443423235006512811521420073334655552310985609430363942592196985066284267178978073187708777885051480289514427 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanH0) - ((q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanP6) / (13 : Rat))) = N3.frac (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((328649384768995171090478434359778011025889089177774818589190541057310879814024671464391049989951920343652946557871240450455231419028831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (222591172616721655122499946644443423235006512811521420073334655552310985609430363942592196985066284267178978073187708777885051480289514427 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5165065449020114471667481229627433232388686876343791533341136640530654969991456847919523726843793045234646886690432460160928003145996495828274113548839238372883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanH0) + ((q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanP6) / (13 : Rat))) = N3.frac (5165065449020114471667481229627433232388686876343791533341136640530654969991456847919523726843793045234646886690432460160928003145996495828274113548839238372883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9186137187 : Int) * 1099511627776 - (36744548747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G031082P04AtanUp - q11EdgeS000G031082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5165065449020114471667481229627433232388686876343791533341136640530654969991456847919523726843793045234646886690432460160928003145996495828274113548839238372883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanH0) + ((q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P04AtanUp - q11EdgeS000G031082P04AtanDown)) = N3.frac (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082P04AtanSeries.lo = N3.frac (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd2f63ccdec6674a
  have hBridge52 : q11EdgeS000G031082P04AtanSeries.hi = N3.frac (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01f8f91727fa1a02
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanH0) - ((q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanP6) / (13 : Rat))) = q11EdgeS000G031082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanH0) + ((q11EdgeS000G031082P04AtanDown * q11EdgeS000G031082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P04AtanUp - q11EdgeS000G031082P04AtanDown)) = q11EdgeS000G031082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ff650faf9878538b : q11EdgeS000G031082P04AtanShifted.lo = N3.frac (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a05754f28fb2225 : q11EdgeS000G031082P04AtanShifted.hi = N3.frac (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanShifted_exact : atanS q11EdgeS000G031082P04AtanReduced = q11EdgeS000G031082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082P04AtanReduced q11EdgeS000G031082P04AtanRatio q11EdgeS000G031082P04AtanIndex q11EdgeS000G031082P04AtanSeries q11EdgeS000G031082P04AtanShifted
    q11EdgeS000G031082P04AtanIndex_exact q11EdgeS000G031082P04AtanRatio_exact q11EdgeS000G031082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P04AtanSeries.lo = N3.frac (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bd2f63ccdec6674a
  have hBridge5 : q11EdgeS000G031082P04AtanSeries.hi = N3.frac (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01f8f91727fa1a02
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082P04AtanSeries.lo) = N3.frac (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082P04AtanSeries.hi) = N3.frac (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082P04AtanShifted.lo = N3.frac (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff650faf9878538b
  have hBridge17 : q11EdgeS000G031082P04AtanShifted.hi = N3.frac (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a05754f28fb2225
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082P04AtanSeries.lo) = q11EdgeS000G031082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082P04AtanSeries.hi) = q11EdgeS000G031082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4a9d58313affe6ef : q11EdgeS000G031082P04AtanPositive.lo = N3.frac (4533758790463661320749604996102063431627800929459163686503599398492995383366126928004504315051106616231494798897627281169313685108656281792511840700188071391128262175188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c2163620332cd0e : q11EdgeS000G031082P04AtanPositive.hi = N3.frac (4533758790466343418485288489197421772916240815747329578533069709505486269039077063221220765825719808841364005678659687120933689004264981858523695776856739499274424070195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P04AtanPositive_exact : atanP q11EdgeS000G031082P04AtanMagnitude = q11EdgeS000G031082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082P04AtanMagnitude q11EdgeS000G031082P04AtanReduced q11EdgeS000G031082P04AtanShifted q11EdgeS000G031082P04AtanPositive
    q11EdgeS000G031082P04AtanReduced_exact q11EdgeS000G031082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P04AtanMagnitude = N3.frac (8279371675511095415299) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (1 : Int) * 276688093550000000000 < (8279371675511095415299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8002683581961095415298 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082P04AtanShifted.lo = N3.frac (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ff650faf9878538b
  have hBridge24 : q11EdgeS000G031082P04AtanShifted.hi = N3.frac (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a05754f28fb2225
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5165065449160733635116465099690017279604720052586237136677480266021105695237781717894660069202112233647141882531326864273291764474321949892747654360461079350803 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4533758790463661320749604996102063431627800929459163686503599398492995383366126928004504315051106616231494798897627281169313685108656281792511840700188071391128262175188968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P04AtanShifted.hi) = N3.frac (4533758790463661320749604996102063431627800929459163686503599398492995383366126928004504315051106616231494798897627281169313685108656281792511840700188071391128262175188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5165065449020114470124924403393552162389762246097798610322541506746811528883247684942008596570440623112482961583923110189377685098805673997530706790432903393773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4533758790466343418485288489197421772916240815747329578533069709505486269039077063221220765825719808841364005678659687120933689004264981858523695776856739499274424070195780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P04AtanShifted.lo) = N3.frac (4533758790466343418485288489197421772916240815747329578533069709505486269039077063221220765825719808841364005678659687120933689004264981858523695776856739499274424070195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082P04AtanPositive.lo = N3.frac (4533758790463661320749604996102063431627800929459163686503599398492995383366126928004504315051106616231494798897627281169313685108656281792511840700188071391128262175188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a9d58313affe6ef
  have hBridge46 : q11EdgeS000G031082P04AtanPositive.hi = N3.frac (4533758790466343418485288489197421772916240815747329578533069709505486269039077063221220765825719808841364005678659687120933689004264981858523695776856739499274424070195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c2163620332cd0e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4533758790463661320749604996102063431627800929459163686503599398492995383366126928004504315051106616231494798897627281169313685108656281792511840700188071391128262175188968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4533758790463661320749604996102063431627800929459163686503599398492995383366126928004504315051106616231494798897627281169313685108656281792511840700188071391128262175188968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P04AtanShifted.hi) = q11EdgeS000G031082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4533758790466343418485288489197421772916240815747329578533069709505486269039077063221220765825719808841364005678659687120933689004264981858523695776856739499274424070195780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4533758790466343418485288489197421772916240815747329578533069709505486269039077063221220765825719808841364005678659687120933689004264981858523695776856739499274424070195780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P04AtanShifted.lo) = q11EdgeS000G031082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082P04AtanValue_exact : atanI q11EdgeS000G031082P04AtanArgument = q11EdgeS000G031082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082P04AtanArgument q11EdgeS000G031082P04AtanMagnitude q11EdgeS000G031082P04AtanPositive q11EdgeS000G031082P04AtanValue
    q11EdgeS000G031082P04AtanMagnitude_exact q11EdgeS000G031082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P04AtanArgument = N3.frac (8279371675511095415299) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (0 : Int) * 276688093550000000000 ≤ (8279371675511095415299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8279371675511095415299 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P04AtanPositive.lo = N3.frac (4533758790463661320749604996102063431627800929459163686503599398492995383366126928004504315051106616231494798897627281169313685108656281792511840700188071391128262175188968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a9d58313affe6ef
  have hBridge10 : q11EdgeS000G031082P04AtanPositive.hi = N3.frac (4533758790466343418485288489197421772916240815747329578533069709505486269039077063221220765825719808841364005678659687120933689004264981858523695776856739499274424070195780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c2163620332cd0e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1690377947381 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4533758790463661320749604996102063431627800929459163686503599398492995383366126928004504315051106616231494798897627281169313685108656281792511840700188071391128262175188968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2820918303752510301580617354568238265887633130977247317021206154330685187101951315408166502794885958306963983671676704079340693016479307812663764423340079040112748749737951232 rfl
  have hInt13 : (4533758790463661320749604996102063431627800929459163686503599398492995383366126928004504315051106616231494798897627281169313685108656281792511840700188071391128262175188968057 : Int) * 1099511627776 < ((1690377947381 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 128079294901123909114265243303745810344339688302949751824291039187121750079019991086171523381521096870269830058842163892863133405708842789079906081928759359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G031082P04AtanPositive.lo) = N3.frac (1690377947381) 1099511627776 := root129_rdn_cert (1690377947381 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1690377947383 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4533758790466343418485288489197421772916240815747329578533069709505486269039077063221220765825719808841364005678659687120933689004264981858523695776856739499274424070195780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2820918352314557384096841376768142693881282862543016072584541335442198594132187325946155979859984173400608039612498623571319854522344585072296644923756111545878453218101428223 rfl
  have hInt17 : (4533758790466343418485288489197421772916240815747329578533069709505486269039077063221220765825719808841364005678659687120933689004264981858523695776856739499274424070195780999 : Int) * 1099511627776 ≤ (1690377947383 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 128079246339076826598041221103841382350689956737180996260955858075608343048783980548182046316422881776625774118020244400883971899843565529447025581512726854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G031082P04AtanPositive.hi) = N3.frac (1690377947383) 1099511627776 := root129_rup_cert (1690377947383 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082P04AtanValue.lo = N3.frac (1690377947381) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G031082P04AtanValue.hi = N3.frac (1690377947383) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690377947381 : Int) * 1099511627776 = (1690377947381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082P04AtanPositive.lo) = q11EdgeS000G031082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690377947383 : Int) * 1099511627776 = (1690377947383 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082P04AtanPositive.hi) = q11EdgeS000G031082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082P04 : EV := ⟨⟨((-808477770213 : Rat) / 1099511627776), ((-808477768953 : Rat) / 1099511627776)⟩, ⟨((554487560543 : Rat) / 1099511627776), ((1108975122607 : Rat) / 2199023255552)⟩, ⟨((1690377947381 : Rat) / 1099511627776), ((1690377947383 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G031082P04AtU_exact : edge q11EdgeS000G031082P04U q11EdgeS000G031082Y = q11EdgeS000G031082P04 := by
  refine q11Edge082_exact q11EdgeS000G031082P04U q11EdgeS000G031082Y q11EdgeS000G031082P04LogArgument q11EdgeS000G031082P04AtanArgument q11EdgeS000G031082P04LogValue q11EdgeS000G031082P04AtanValue q11EdgeS000G031082P04
    q11EdgeS000G031082P04LogArgument_exact q11EdgeS000G031082P04AtanArgument_exact q11EdgeS000G031082P04LogValue_exact q11EdgeS000G031082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P04U = N3.frac (8279371675511095415299) (5002919711718401005000) := rfl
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
  have hInt18 : (0 : Int) * 5002919711718401005000 ≤ (8279371675511095415299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8279371675511095415299 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082P04LogValue.lo = N3.frac (554487560543) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G031082P04LogValue.hi = N3.frac (1108975122607) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (554487560543 : Int) * (1099511627776 : Int) = (554487560543 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.lo) = N3.frac (554487560543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1108975122607 : Int) * (2199023255552 : Int) = (1108975122607 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.hi) = N3.frac (1108975122607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082P04AtanValue.lo = N3.frac (1690377947381) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G031082P04AtanValue.hi = N3.frac (1690377947383) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((554487560543 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545024067233 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.lo) - (1 : Rat)) = N3.frac (-545024067233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (323574611521419750067027312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8279371675511095415299 : Int) * (-545024067233 : Int) * (323574611521419750067027312640000 : Int) = (-265438636748279713368552954870451 : Int) * 5002919711718401005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.lo) - (1 : Rat))) = N3.frac (-265438636748279713368552954870451) (323574611521419750067027312640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (1690377947381 : Int) * (8594950618537712111155412992 : Int) = (730792893187204852332109375 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082P04AtanValue.lo) = N3.frac (730792893187204852332109375) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (323574611521419750067027312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-265438636748279713368552954870451 : Int) * 8594950618537712111155412992 + (730792893187204852332109375 : Int) * 323574611521419750067027312640000) * (5500768395864135751139464314880000 : Int) = (-4044749373080944021772850232797667 : Int) * 323574611521419750067027312640000 * 8594950618537712111155412992 := rfl
  have hBridge57 : ((q11EdgeS000G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P04AtanValue.lo)) = N3.frac (-4044749373080944021772850232797667) (5500768395864135751139464314880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1108975122607 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1090048132945 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1090048132945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8279371675511095415299 : Int) * (-1090048132945 : Int) * (2200307358345654300455785725952000 : Int) = (-1804982727369717187215684867785111 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1804982727369717187215684867785111) (2200307358345654300455785725952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (1690377947383 : Int) * (8594950618537712111155412992 : Int) = (730792893188069502624453125 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082P04AtanValue.hi) = N3.frac (730792893188069502624453125) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1804982727369717187215684867785111 : Int) * 8594950618537712111155412992 + (730792893188069502624453125 : Int) * 2200307358345654300455785725952000) * (2200307358345654300455785725952000 : Int) = (-1617899746713571394543824867785111 : Int) * 2200307358345654300455785725952000 * 8594950618537712111155412992 := rfl
  have hBridge77 : ((q11EdgeS000G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P04AtanValue.hi)) = N3.frac (-1617899746713571394543824867785111) (2200307358345654300455785725952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5500768395864135751139464314880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-808477770213 : Int) * 5500768395864135751139464314880000 ≤ (-4044749373080944021772850232797667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4193085791367438495042731044241408 rfl
  have hInt80 : (-4044749373080944021772850232797667 : Int) * 1099511627776 < ((-808477770213 : Int)+1) * 5500768395864135751139464314880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1307682604496697256096733270638591 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P04AtanValue.lo))) = N3.frac (-808477770213) 1099511627776 := root129_rdn_cert (-808477770213 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2200307358345654300455785725952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-808477768953 : Int)-1) * 2200307358345654300455785725952000 < (-1617899746713571394543824867785111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 946990748578023691276838307364863 rfl
  have hInt84 : (-1617899746713571394543824867785111 : Int) * 1099511627776 ≤ (-808477768953 : Int) * 2200307358345654300455785725952000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1253316609767630609178947418587136 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P04AtanValue.hi))) = N3.frac (-808477768953) 1099511627776 := root129_rup_cert (-808477768953 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082P04.g.lo = N3.frac (-808477770213) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-808477770213 : Int) * 1099511627776 = (-808477770213 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P04AtanValue.lo))) = q11EdgeS000G031082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082P04.g.hi = N3.frac (-808477768953) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-808477768953 : Int) * 1099511627776 = (-808477768953 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P04AtanValue.hi))) = q11EdgeS000G031082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082P04.l.lo = N3.frac (554487560543) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (554487560543 : Int) * 1099511627776 = (554487560543 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.lo) = q11EdgeS000G031082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082P04.l.hi = N3.frac (1108975122607) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1108975122607 : Int) * 2199023255552 = (1108975122607 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P04LogValue.hi) = q11EdgeS000G031082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082P04.a.lo = N3.frac (1690377947381) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1690377947381 : Int) * 1099511627776 = (1690377947381 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G031082P04AtanValue.lo = q11EdgeS000G031082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082P04.a.hi = N3.frac (1690377947383) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1690377947383 : Int) * 1099511627776 = (1690377947383 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G031082P04AtanValue.hi = q11EdgeS000G031082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082P04_exact : edge (q11EdgeS000G031082X - pinnedEdge 4) q11EdgeS000G031082Y = q11EdgeS000G031082P04 := by
  rw [q11EdgeS000G031082P04U_exact]
  exact q11EdgeS000G031082P04AtU_exact

end Li2Lean.P0.Q11Data
end
