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
def q11EdgeS000G031082P01U : Rat := ((5077733283702747896087 : Rat) / 2501459855859200502500)
def q11EdgeS000G031082P01LogArgument : Rat := ((25802514375700774240432850332696704949911569 : Rat) / 6257301410475132154537379778496252506250000)
def q11EdgeS000G031082P01AtanArgument : Rat := ((5077733283702747896087 : Rat) / 138344046775000000000)
theorem q11EdgeS000G031082P01U_exact : q11EdgeS000G031082X - pinnedEdge 1 = q11EdgeS000G031082P01U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 32 - (12 : Int) * 5002919711718401005000) * (2501459855859200502500 : Int) = (5077733283702747896087 : Int) * 5002919711718401005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G031082X - pinnedEdge 1) = N3.frac (5077733283702747896087) (2501459855859200502500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082P01U = N3.frac (5077733283702747896087) (2501459855859200502500) := rfl
  have hInt9 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5077733283702747896087 : Int) * 2501459855859200502500 = (5077733283702747896087 : Int) * 2501459855859200502500 := rfl
  have hBridge12 : (q11EdgeS000G031082X - pinnedEdge 1) = q11EdgeS000G031082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082P01LogArgument_exact : q11EdgeS000G031082P01U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082P01LogArgument := by
  have hBridge1 : q11EdgeS000G031082P01U = N3.frac (5077733283702747896087) (2501459855859200502500) := rfl
  have hInt2 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5077733283702747896087 : Int) * (5077733283702747896087 : Int) * (6257301410475132154537379778496252506250000 : Int) = (25783375300422690852532225332696704949911569 : Int) * 2501459855859200502500 * 2501459855859200502500 := rfl
  have hBridge6 : (q11EdgeS000G031082P01U * q11EdgeS000G031082P01U) = N3.frac (25783375300422690852532225332696704949911569) (6257301410475132154537379778496252506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01U ^ 2) = (q11EdgeS000G031082P01U * q11EdgeS000G031082P01U) := pow_two q11EdgeS000G031082P01U
  have hBridge8 : (q11EdgeS000G031082P01U ^ 2) = N3.frac (25783375300422690852532225332696704949911569) (6257301410475132154537379778496252506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt10 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55337618710000000 : Int) * (55337618710000000 : Int) * (1001168225676021144725980764559400401 : Int) = (3062252044493342064100000000000000 : Int) * 1000583942343680201 * 1000583942343680201 := rfl
  have hBridge14 : (q11EdgeS000G031082Y * q11EdgeS000G031082Y) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G031082Y ^ 2) = (q11EdgeS000G031082Y * q11EdgeS000G031082Y) := pow_two q11EdgeS000G031082Y
  have hBridge16 : (q11EdgeS000G031082Y ^ 2) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := hBridge15.trans hBridge14
  have hInt17 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25783375300422690852532225332696704949911569 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 6257301410475132154537379778496252506250000) * (6257301410475132154537379778496252506250000 : Int) = (25802514375700774240432850332696704949911569 : Int) * 6257301410475132154537379778496252506250000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082P01U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (25802514375700774240432850332696704949911569) (6257301410475132154537379778496252506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082P01LogArgument = N3.frac (25802514375700774240432850332696704949911569) (6257301410475132154537379778496252506250000) := rfl
  have hInt23 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25802514375700774240432850332696704949911569 : Int) * 6257301410475132154537379778496252506250000 = (25802514375700774240432850332696704949911569 : Int) * 6257301410475132154537379778496252506250000 := rfl
  have hBridge26 : ((q11EdgeS000G031082P01U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082P01AtanArgument_exact : q11EdgeS000G031082P01U / q11EdgeS000G031082Y = q11EdgeS000G031082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G031082P01U = N3.frac (5077733283702747896087) (2501459855859200502500) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (138344046775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5077733283702747896087 : Int) * 1000583942343680201 * (138344046775000000000 : Int) = (5077733283702747896087 : Int) * 2501459855859200502500 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082P01U / q11EdgeS000G031082Y) = N3.frac (5077733283702747896087) (138344046775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082P01AtanArgument = N3.frac (5077733283702747896087) (138344046775000000000) := rfl
  have hInt10 : (138344046775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (138344046775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5077733283702747896087 : Int) * 138344046775000000000 = (5077733283702747896087 : Int) * 138344046775000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082P01U / q11EdgeS000G031082Y) = q11EdgeS000G031082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082P01LogK : Int := 2
def q11EdgeS000G031082P01LogDown : Rat := ((1133482420011 : Rat) / 1099511627776)
def q11EdgeS000G031082P01LogUp : Rat := ((283370605003 : Rat) / 274877906944)
def q11EdgeS000G031082P01LogY : Rat := ((33970792235 : Rat) / 2232994047787)
theorem q11EdgeS000G031082P01LogK_exact : logRed q11EdgeS000G031082P01LogArgument = q11EdgeS000G031082P01LogK := by
  have hBridge1 : q11EdgeS000G031082P01LogArgument = N3.frac (25802514375700774240432850332696704949911569) (6257301410475132154537379778496252506250000) := rfl
  have hInt2 : (6257301410475132154537379778496252506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2613079681861131503763307730069384534120529 : Int) * 25802514375700774240432850332696704949911569 + (-10775256237968849992927922875137239320797878 : Int) * 6257301410475132154537379778496252506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082P01LogArgument.num = (25802514375700774240432850332696704949911569 : Int) ∧ q11EdgeS000G031082P01LogArgument.den = (6257301410475132154537379778496252506250000 : Nat) := N3.canonical hInt2 (2613079681861131503763307730069384534120529) (-10775256237968849992927922875137239320797878) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25802514375700774240432850332696704949911569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25802514375700774240432850332696704949911569 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25802514375700774240432850332696704949911569 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6257301410475132154537379778496252506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6257301410475132154537379778496252506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6257301410475132154537379778496252506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25802514375700774240432850332696704949911569 : Int) * 1 * (25029205641900528618149519113985010025000000 : Int) = (25802514375700774240432850332696704949911569 : Int) * 6257301410475132154537379778496252506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082P01LogArgument / pow2z (2 : Int)) = N3.frac (25802514375700774240432850332696704949911569) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25802514375700774240432850332696704949911569 : Int) * 3 ≤ (4 : Int) * 25029205641900528618149519113985010025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22709279440499791751299525457849925250265293 rfl
  have hBridge42 : (q11EdgeS000G031082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt45 : (2 : Int) * 25029205641900528618149519113985010025000000 ≤ (25802514375700774240432850332696704949911569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27349131843301265484999512770120094799734707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G031082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G031082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25802514375700774240432850332696704949911569 : Int) - (Nat.log2 6257301410475132154537379778496252506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G031082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G031082P01LogDown_exact : rdn (q11EdgeS000G031082P01LogArgument / pow2z q11EdgeS000G031082P01LogK) = q11EdgeS000G031082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G031082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P01LogArgument = N3.frac (25802514375700774240432850332696704949911569) (6257301410475132154537379778496252506250000) := rfl
  have hInt10 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25802514375700774240432850332696704949911569 : Int) * 1 * (25029205641900528618149519113985010025000000 : Int) = (25802514375700774240432850332696704949911569 : Int) * 6257301410475132154537379778496252506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P01LogArgument / pow2z q11EdgeS000G031082P01LogK) = N3.frac (25802514375700774240432850332696704949911569) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25029205641900528618149519113985010025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133482420011 : Int) * 25029205641900528618149519113985010025000000 ≤ (25802514375700774240432850332696704949911569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6012866361534602171107498073770168169140544 rfl
  have hInt18 : (25802514375700774240432850332696704949911569 : Int) * 1099511627776 < ((1133482420011 : Int)+1) * 25029205641900528618149519113985010025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19016339280365926447042021040214841855859455 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082P01LogArgument / pow2z q11EdgeS000G031082P01LogK)) = N3.frac (1133482420011) 1099511627776 := root129_rdn_cert (1133482420011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P01LogDown = N3.frac (1133482420011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133482420011 : Int) * 1099511627776 = (1133482420011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082P01LogArgument / pow2z q11EdgeS000G031082P01LogK)) = q11EdgeS000G031082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P01LogUp_exact : rup (q11EdgeS000G031082P01LogArgument / pow2z q11EdgeS000G031082P01LogK) = q11EdgeS000G031082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G031082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P01LogArgument = N3.frac (25802514375700774240432850332696704949911569) (6257301410475132154537379778496252506250000) := rfl
  have hInt10 : (6257301410475132154537379778496252506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25802514375700774240432850332696704949911569 : Int) * 1 * (25029205641900528618149519113985010025000000 : Int) = (25802514375700774240432850332696704949911569 : Int) * 6257301410475132154537379778496252506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P01LogArgument / pow2z q11EdgeS000G031082P01LogK) = N3.frac (25802514375700774240432850332696704949911569) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25029205641900528618149519113985010025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133482420012 : Int)-1) * 25029205641900528618149519113985010025000000 < (25802514375700774240432850332696704949911569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6012866361534602171107498073770168169140543 rfl
  have hInt18 : (25802514375700774240432850332696704949911569 : Int) * 1099511627776 ≤ (1133482420012 : Int) * 25029205641900528618149519113985010025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19016339280365926447042021040214841855859456 rfl
  have hBridge19 : (rup (q11EdgeS000G031082P01LogArgument / pow2z q11EdgeS000G031082P01LogK)) = N3.frac (1133482420012) 1099511627776 := root129_rup_cert (1133482420012 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P01LogUp = N3.frac (283370605003) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133482420012 : Int) * 274877906944 = (283370605003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082P01LogArgument / pow2z q11EdgeS000G031082P01LogK)) = q11EdgeS000G031082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P01LogY_exact : logCoordinate q11EdgeS000G031082P01LogDown = q11EdgeS000G031082P01LogY := by
  have hBridge1 : q11EdgeS000G031082P01LogDown = N3.frac (1133482420011) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1133482420011 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (33970792235 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082P01LogDown - (1 : Rat)) = N3.frac (33970792235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1133482420011 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2232994047787 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082P01LogDown + (1 : Rat)) = N3.frac (2232994047787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33970792235 : Int) * 1099511627776 * (2232994047787 : Int) = (33970792235 : Int) * 1099511627776 * (2232994047787 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082P01LogDown - (1 : Rat)) / (q11EdgeS000G031082P01LogDown + (1 : Rat))) = N3.frac (33970792235) (2232994047787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082P01LogDown = ((q11EdgeS000G031082P01LogDown - (1 : Rat)) / (q11EdgeS000G031082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082P01LogDown = N3.frac (33970792235) (2232994047787) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt23 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33970792235 : Int) * 2232994047787 = (33970792235 : Int) * 2232994047787 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082P01LogDown = q11EdgeS000G031082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082P01LogH0 : Rat := ((2136202389196147147178399731718292087992744307076870820763566006675472080578041044481717550038417190963270387251516443198082332 : Rat) / 2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357)
def q11EdgeS000G031082P01LogH1 : Rat := ((142814668675208088057581212133439000822807523617189854835368314448606273674818321069227175687235218791 : Rat) / 428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253)
def q11EdgeS000G031082P01LogH2 : Rat := ((85927154229922604774997868899661614188299552478031437865833210575339120969312 : Rat) / 429564745535150538539206008434429467411846948033088408730582975591919069627185)
def q11EdgeS000G031082P01LogH3 : Rat := ((2461861635533616997217900443362754886316370311186239 : Rat) / 17229929336717305003695797007548547374405007983457573)
def q11EdgeS000G031082P01LogH4 : Rat := ((54859272724499541062228084 : Rat) / 493639979327764913120139531)
def q11EdgeS000G031082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P01LogP1 : Rat := ((1154014725073536295225 : Rat) / 4986262417452170839597369)
def q11EdgeS000G031082P01LogP2 : Rat := ((1331749985686549560028601962965418357800625 : Rat) / 24862812895695966816299851381743935605202031722161)
def q11EdgeS000G031082P01LogP3 : Rat := ((1536859093598749386828613719183854584079879385027986441689515625 : Rat) / 123972509533953979376394230428406772701831731034080348839995086750914594409)
def q11EdgeS000G031082P01LogP4 : Rat := ((1773558024376124958011044825875799837218320563294608486249864365230955593787250390625 : Rat) / 618159465086385666495068452050603930585074372395943865639740015795230881516632887701569339498509921)
def q11EdgeS000G031082P01LogP5 : Rat := ((2046712075902378026463942913049524954428856505824966069963424135024961160129436243896856373690996572265625 : Rat) / 3082305308752582191545027454098131371763478560110125199734480973097763218101515181722183471208654507935054901995279091997849)
def q11EdgeS000G031082P01LogP6 : Rat := ((2361935873577169528509959682052151820537410744728944180634678300335631783487538138021100359293526979064221908190713047119140625 : Rat) / 15369183120146310312758548330554300130331535713392052314103145523092373020459898429146988600390956725732741205577247115151683846358876444432974059281)
theorem q11EdgeS000G031082P01LogH6_exact : hsum (q11EdgeS000G031082P01LogY ^ 2) 6 0 = q11EdgeS000G031082P01LogH6 := by
  have hBridge1 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt2 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge6 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge8 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082P01LogH5_exact : hsum (q11EdgeS000G031082P01LogY ^ 2) 5 1 = q11EdgeS000G031082P01LogH5 := by
  have hBridge1 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt2 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge6 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge8 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1154014725073536295225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4986262417452170839597369 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH6)) = q11EdgeS000G031082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P01LogY ^ 2) 5 0 q11EdgeS000G031082P01LogH6 q11EdgeS000G031082P01LogH5 q11EdgeS000G031082P01LogH6_exact hBridge32
theorem q11EdgeS000G031082P01LogH4_exact : hsum (q11EdgeS000G031082P01LogY ^ 2) 4 2 = q11EdgeS000G031082P01LogH4 := by
  have hBridge1 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt2 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge6 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge8 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P01LogH4 = N3.frac (54859272724499541062228084) (493639979327764913120139531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54848886591973879235571059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1154014725073536295225 : Int) * (1 : Int) * (54848886591973879235571059 : Int) = (1154014725073536295225 : Int) * 4986262417452170839597369 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH5) = N3.frac (1154014725073536295225) (54848886591973879235571059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54848886591973879235571059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493639979327764913120139531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54848886591973879235571059 + (1154014725073536295225 : Int) * 9) * (493639979327764913120139531 : Int) = (54859272724499541062228084 : Int) * 9 * 54848886591973879235571059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH5)) = N3.frac (54859272724499541062228084) (493639979327764913120139531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493639979327764913120139531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493639979327764913120139531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54859272724499541062228084 : Int) * 493639979327764913120139531 = (54859272724499541062228084 : Int) * 493639979327764913120139531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH5)) = q11EdgeS000G031082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P01LogY ^ 2) 4 1 q11EdgeS000G031082P01LogH5 q11EdgeS000G031082P01LogH4 q11EdgeS000G031082P01LogH5_exact hBridge32
theorem q11EdgeS000G031082P01LogH3_exact : hsum (q11EdgeS000G031082P01LogY ^ 2) 3 3 = q11EdgeS000G031082P01LogH3 := by
  have hBridge1 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt2 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge6 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge8 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P01LogH3 = N3.frac (2461861635533616997217900443362754886316370311186239) (17229929336717305003695797007548547374405007983457573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P01LogH4 = N3.frac (54859272724499541062228084) (493639979327764913120139531) := rfl
  have hInt19 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493639979327764913120139531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2461418476673900714813685286792649624915001140493939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1154014725073536295225 : Int) * (54859272724499541062228084 : Int) * (2461418476673900714813685286792649624915001140493939 : Int) = (63308408530897486316450938586465914481310098900 : Int) * 4986262417452170839597369 * 493639979327764913120139531 := rfl
  have hBridge23 : ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH4) = N3.frac (63308408530897486316450938586465914481310098900) (2461418476673900714813685286792649624915001140493939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2461418476673900714813685286792649624915001140493939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17229929336717305003695797007548547374405007983457573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2461418476673900714813685286792649624915001140493939 + (63308408530897486316450938586465914481310098900 : Int) * 7) * (17229929336717305003695797007548547374405007983457573 : Int) = (2461861635533616997217900443362754886316370311186239 : Int) * 7 * 2461418476673900714813685286792649624915001140493939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH4)) = N3.frac (2461861635533616997217900443362754886316370311186239) (17229929336717305003695797007548547374405007983457573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17229929336717305003695797007548547374405007983457573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17229929336717305003695797007548547374405007983457573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2461861635533616997217900443362754886316370311186239 : Int) * 17229929336717305003695797007548547374405007983457573 = (2461861635533616997217900443362754886316370311186239 : Int) * 17229929336717305003695797007548547374405007983457573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH4)) = q11EdgeS000G031082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P01LogY ^ 2) 3 2 q11EdgeS000G031082P01LogH4 q11EdgeS000G031082P01LogH3 q11EdgeS000G031082P01LogH4_exact hBridge32
theorem q11EdgeS000G031082P01LogH2_exact : hsum (q11EdgeS000G031082P01LogY ^ 2) 2 4 = q11EdgeS000G031082P01LogH2 := by
  have hBridge1 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt2 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge6 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge8 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P01LogH2 = N3.frac (85927154229922604774997868899661614188299552478031437865833210575339120969312) (429564745535150538539206008434429467411846948033088408730582975591919069627185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P01LogH3 = N3.frac (2461861635533616997217900443362754886316370311186239) (17229929336717305003695797007548547374405007983457573) := rfl
  have hInt19 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17229929336717305003695797007548547374405007983457573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85912949107030107707841201686885893482369389606617681746116595118383813925437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1154014725073536295225 : Int) * (2461861635533616997217900443362754886316370311186239 : Int) * (85912949107030107707841201686885893482369389606617681746116595118383813925437 : Int) = (2841024578499413431333442555144141186032574282751223943323091391061408775 : Int) * 4986262417452170839597369 * 17229929336717305003695797007548547374405007983457573 := rfl
  have hBridge23 : ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH3) = N3.frac (2841024578499413431333442555144141186032574282751223943323091391061408775) (85912949107030107707841201686885893482369389606617681746116595118383813925437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85912949107030107707841201686885893482369389606617681746116595118383813925437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429564745535150538539206008434429467411846948033088408730582975591919069627185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85912949107030107707841201686885893482369389606617681746116595118383813925437 + (2841024578499413431333442555144141186032574282751223943323091391061408775 : Int) * 5) * (429564745535150538539206008434429467411846948033088408730582975591919069627185 : Int) = (85927154229922604774997868899661614188299552478031437865833210575339120969312 : Int) * 5 * 85912949107030107707841201686885893482369389606617681746116595118383813925437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH3)) = N3.frac (85927154229922604774997868899661614188299552478031437865833210575339120969312) (429564745535150538539206008434429467411846948033088408730582975591919069627185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429564745535150538539206008434429467411846948033088408730582975591919069627185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429564745535150538539206008434429467411846948033088408730582975591919069627185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85927154229922604774997868899661614188299552478031437865833210575339120969312 : Int) * 429564745535150538539206008434429467411846948033088408730582975591919069627185 = (85927154229922604774997868899661614188299552478031437865833210575339120969312 : Int) * 429564745535150538539206008434429467411846948033088408730582975591919069627185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH3)) = q11EdgeS000G031082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P01LogY ^ 2) 2 3 q11EdgeS000G031082P01LogH3 q11EdgeS000G031082P01LogH2 q11EdgeS000G031082P01LogH3_exact hBridge32
theorem q11EdgeS000G031082P01LogH1_exact : hsum (q11EdgeS000G031082P01LogY ^ 2) 1 5 = q11EdgeS000G031082P01LogH1 := by
  have hBridge1 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt2 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge6 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge8 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P01LogH1 = N3.frac (142814668675208088057581212133439000822807523617189854835368314448606273674818321069227175687235218791) (428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P01LogH2 = N3.frac (85927154229922604774997868899661614188299552478031437865833210575339120969312) (429564745535150538539206008434429467411846948033088408730582975591919069627185) := rfl
  have hInt19 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429564745535150538539206008434429467411846948033088408730582975591919069627185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1154014725073536295225 : Int) * (85927154229922604774997868899661614188299552478031437865833210575339120969312 : Int) * (428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253 : Int) = (19832240252999097220399709749492857655343593726821872588370799907940044476124010164658263079427040 : Int) * 4986262417452170839597369 * 429564745535150538539206008434429467411846948033088408730582975591919069627185 := rfl
  have hBridge23 : ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH2) = N3.frac (19832240252999097220399709749492857655343593726821872588370799907940044476124010164658263079427040) (428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253 + (19832240252999097220399709749492857655343593726821872588370799907940044476124010164658263079427040 : Int) * 3) * (428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253 : Int) = (142814668675208088057581212133439000822807523617189854835368314448606273674818321069227175687235218791 : Int) * 3 * 428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH2)) = N3.frac (142814668675208088057581212133439000822807523617189854835368314448606273674818321069227175687235218791) (428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142814668675208088057581212133439000822807523617189854835368314448606273674818321069227175687235218791 : Int) * 428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253 = (142814668675208088057581212133439000822807523617189854835368314448606273674818321069227175687235218791 : Int) * 428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH2)) = q11EdgeS000G031082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P01LogY ^ 2) 1 4 q11EdgeS000G031082P01LogH2 q11EdgeS000G031082P01LogH1 q11EdgeS000G031082P01LogH2_exact hBridge32
theorem q11EdgeS000G031082P01LogH0_exact : hsum (q11EdgeS000G031082P01LogY ^ 2) 0 6 = q11EdgeS000G031082P01LogH0 := by
  have hBridge1 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt2 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge6 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge8 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P01LogH0 = N3.frac (2136202389196147147178399731718292087992744307076870820763566006675472080578041044481717550038417190963270387251516443198082332) (2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P01LogH1 = N3.frac (142814668675208088057581212133439000822807523617189854835368314448606273674818321069227175687235218791) (428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253) := rfl
  have hInt19 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1154014725073536295225 : Int) * (142814668675208088057581212133439000822807523617189854835368314448606273674818321069227175687235218791 : Int) * (2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357 : Int) = (164810230607688437695706028287047360653664920554057347570692318722170433691023548244404490819616964277340168788032443572975 : Int) * 4986262417452170839597369 * 428384509304865266881082437271068523895456540070389098888339830946095000891026591177187552272467375253 := rfl
  have hBridge23 : ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH1) = N3.frac (164810230607688437695706028287047360653664920554057347570692318722170433691023548244404490819616964277340168788032443572975) (2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357 + (164810230607688437695706028287047360653664920554057347570692318722170433691023548244404490819616964277340168788032443572975 : Int) * 1) * (2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357 : Int) = (2136202389196147147178399731718292087992744307076870820763566006675472080578041044481717550038417190963270387251516443198082332 : Int) * 1 * 2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH1)) = N3.frac (2136202389196147147178399731718292087992744307076870820763566006675472080578041044481717550038417190963270387251516443198082332) (2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2136202389196147147178399731718292087992744307076870820763566006675472080578041044481717550038417190963270387251516443198082332 : Int) * 2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357 = (2136202389196147147178399731718292087992744307076870820763566006675472080578041044481717550038417190963270387251516443198082332 : Int) * 2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P01LogY ^ 2) * q11EdgeS000G031082P01LogH1)) = q11EdgeS000G031082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P01LogY ^ 2) 0 5 q11EdgeS000G031082P01LogH1 q11EdgeS000G031082P01LogH0 q11EdgeS000G031082P01LogH1_exact hBridge32
theorem q11EdgeS000G031082P01LogP0_exact : (q11EdgeS000G031082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P01LogP0 := by
  have hBridge1 : q11EdgeS000G031082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082P01LogP1_exact : (q11EdgeS000G031082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P01LogP1 := by
  have hBridge1 : q11EdgeS000G031082P01LogP1 = N3.frac (1154014725073536295225) (4986262417452170839597369) := rfl
  have hBridge2 : q11EdgeS000G031082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt4 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge8 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge10 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1154014725073536295225 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 1 * 4986262417452170839597369 := rfl
  have hBridge15 : (q11EdgeS000G031082P01LogP0 * (q11EdgeS000G031082P01LogY ^ 2)) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1154014725073536295225 : Int) * 4986262417452170839597369 = (1154014725073536295225 : Int) * 4986262417452170839597369 := rfl
  have hBridge19 : (q11EdgeS000G031082P01LogP0 * (q11EdgeS000G031082P01LogY ^ 2)) = q11EdgeS000G031082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P01LogY ^ 2) 0 q11EdgeS000G031082P01LogP0 q11EdgeS000G031082P01LogP1 q11EdgeS000G031082P01LogP0_exact hBridge19
theorem q11EdgeS000G031082P01LogP2_exact : (q11EdgeS000G031082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P01LogP2 := by
  have hBridge1 : q11EdgeS000G031082P01LogP2 = N3.frac (1331749985686549560028601962965418357800625) (24862812895695966816299851381743935605202031722161) := rfl
  have hBridge2 : q11EdgeS000G031082P01LogP1 = N3.frac (1154014725073536295225) (4986262417452170839597369) := rfl
  have hBridge3 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt4 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge8 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge10 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge9.trans hBridge8
  have hInt11 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24862812895695966816299851381743935605202031722161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1154014725073536295225 : Int) * (1154014725073536295225 : Int) * (24862812895695966816299851381743935605202031722161 : Int) = (1331749985686549560028601962965418357800625 : Int) * 4986262417452170839597369 * 4986262417452170839597369 := rfl
  have hBridge15 : (q11EdgeS000G031082P01LogP1 * (q11EdgeS000G031082P01LogY ^ 2)) = N3.frac (1331749985686549560028601962965418357800625) (24862812895695966816299851381743935605202031722161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24862812895695966816299851381743935605202031722161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24862812895695966816299851381743935605202031722161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1331749985686549560028601962965418357800625 : Int) * 24862812895695966816299851381743935605202031722161 = (1331749985686549560028601962965418357800625 : Int) * 24862812895695966816299851381743935605202031722161 := rfl
  have hBridge19 : (q11EdgeS000G031082P01LogP1 * (q11EdgeS000G031082P01LogY ^ 2)) = q11EdgeS000G031082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P01LogY ^ 2) 1 q11EdgeS000G031082P01LogP1 q11EdgeS000G031082P01LogP2 q11EdgeS000G031082P01LogP1_exact hBridge19
theorem q11EdgeS000G031082P01LogP3_exact : (q11EdgeS000G031082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P01LogP3 := by
  have hBridge1 : q11EdgeS000G031082P01LogP3 = N3.frac (1536859093598749386828613719183854584079879385027986441689515625) (123972509533953979376394230428406772701831731034080348839995086750914594409) := rfl
  have hBridge2 : q11EdgeS000G031082P01LogP2 = N3.frac (1331749985686549560028601962965418357800625) (24862812895695966816299851381743935605202031722161) := rfl
  have hBridge3 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt4 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge8 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge10 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge9.trans hBridge8
  have hInt11 : (24862812895695966816299851381743935605202031722161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123972509533953979376394230428406772701831731034080348839995086750914594409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1331749985686549560028601962965418357800625 : Int) * (1154014725073536295225 : Int) * (123972509533953979376394230428406772701831731034080348839995086750914594409 : Int) = (1536859093598749386828613719183854584079879385027986441689515625 : Int) * 24862812895695966816299851381743935605202031722161 * 4986262417452170839597369 := rfl
  have hBridge15 : (q11EdgeS000G031082P01LogP2 * (q11EdgeS000G031082P01LogY ^ 2)) = N3.frac (1536859093598749386828613719183854584079879385027986441689515625) (123972509533953979376394230428406772701831731034080348839995086750914594409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123972509533953979376394230428406772701831731034080348839995086750914594409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123972509533953979376394230428406772701831731034080348839995086750914594409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1536859093598749386828613719183854584079879385027986441689515625 : Int) * 123972509533953979376394230428406772701831731034080348839995086750914594409 = (1536859093598749386828613719183854584079879385027986441689515625 : Int) * 123972509533953979376394230428406772701831731034080348839995086750914594409 := rfl
  have hBridge19 : (q11EdgeS000G031082P01LogP2 * (q11EdgeS000G031082P01LogY ^ 2)) = q11EdgeS000G031082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P01LogY ^ 2) 2 q11EdgeS000G031082P01LogP2 q11EdgeS000G031082P01LogP3 q11EdgeS000G031082P01LogP2_exact hBridge19
theorem q11EdgeS000G031082P01LogP4_exact : (q11EdgeS000G031082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P01LogP4 := by
  have hBridge1 : q11EdgeS000G031082P01LogP4 = N3.frac (1773558024376124958011044825875799837218320563294608486249864365230955593787250390625) (618159465086385666495068452050603930585074372395943865639740015795230881516632887701569339498509921) := rfl
  have hBridge2 : q11EdgeS000G031082P01LogP3 = N3.frac (1536859093598749386828613719183854584079879385027986441689515625) (123972509533953979376394230428406772701831731034080348839995086750914594409) := rfl
  have hBridge3 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt4 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge8 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge10 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge9.trans hBridge8
  have hInt11 : (123972509533953979376394230428406772701831731034080348839995086750914594409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (618159465086385666495068452050603930585074372395943865639740015795230881516632887701569339498509921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1536859093598749386828613719183854584079879385027986441689515625 : Int) * (1154014725073536295225 : Int) * (618159465086385666495068452050603930585074372395943865639740015795230881516632887701569339498509921 : Int) = (1773558024376124958011044825875799837218320563294608486249864365230955593787250390625 : Int) * 123972509533953979376394230428406772701831731034080348839995086750914594409 * 4986262417452170839597369 := rfl
  have hBridge15 : (q11EdgeS000G031082P01LogP3 * (q11EdgeS000G031082P01LogY ^ 2)) = N3.frac (1773558024376124958011044825875799837218320563294608486249864365230955593787250390625) (618159465086385666495068452050603930585074372395943865639740015795230881516632887701569339498509921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (618159465086385666495068452050603930585074372395943865639740015795230881516632887701569339498509921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (618159465086385666495068452050603930585074372395943865639740015795230881516632887701569339498509921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1773558024376124958011044825875799837218320563294608486249864365230955593787250390625 : Int) * 618159465086385666495068452050603930585074372395943865639740015795230881516632887701569339498509921 = (1773558024376124958011044825875799837218320563294608486249864365230955593787250390625 : Int) * 618159465086385666495068452050603930585074372395943865639740015795230881516632887701569339498509921 := rfl
  have hBridge19 : (q11EdgeS000G031082P01LogP3 * (q11EdgeS000G031082P01LogY ^ 2)) = q11EdgeS000G031082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P01LogY ^ 2) 3 q11EdgeS000G031082P01LogP3 q11EdgeS000G031082P01LogP4 q11EdgeS000G031082P01LogP3_exact hBridge19
theorem q11EdgeS000G031082P01LogP5_exact : (q11EdgeS000G031082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P01LogP5 := by
  have hBridge1 : q11EdgeS000G031082P01LogP5 = N3.frac (2046712075902378026463942913049524954428856505824966069963424135024961160129436243896856373690996572265625) (3082305308752582191545027454098131371763478560110125199734480973097763218101515181722183471208654507935054901995279091997849) := rfl
  have hBridge2 : q11EdgeS000G031082P01LogP4 = N3.frac (1773558024376124958011044825875799837218320563294608486249864365230955593787250390625) (618159465086385666495068452050603930585074372395943865639740015795230881516632887701569339498509921) := rfl
  have hBridge3 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt4 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge8 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge10 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge9.trans hBridge8
  have hInt11 : (618159465086385666495068452050603930585074372395943865639740015795230881516632887701569339498509921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3082305308752582191545027454098131371763478560110125199734480973097763218101515181722183471208654507935054901995279091997849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1773558024376124958011044825875799837218320563294608486249864365230955593787250390625 : Int) * (1154014725073536295225 : Int) * (3082305308752582191545027454098131371763478560110125199734480973097763218101515181722183471208654507935054901995279091997849 : Int) = (2046712075902378026463942913049524954428856505824966069963424135024961160129436243896856373690996572265625 : Int) * 618159465086385666495068452050603930585074372395943865639740015795230881516632887701569339498509921 * 4986262417452170839597369 := rfl
  have hBridge15 : (q11EdgeS000G031082P01LogP4 * (q11EdgeS000G031082P01LogY ^ 2)) = N3.frac (2046712075902378026463942913049524954428856505824966069963424135024961160129436243896856373690996572265625) (3082305308752582191545027454098131371763478560110125199734480973097763218101515181722183471208654507935054901995279091997849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3082305308752582191545027454098131371763478560110125199734480973097763218101515181722183471208654507935054901995279091997849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3082305308752582191545027454098131371763478560110125199734480973097763218101515181722183471208654507935054901995279091997849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2046712075902378026463942913049524954428856505824966069963424135024961160129436243896856373690996572265625 : Int) * 3082305308752582191545027454098131371763478560110125199734480973097763218101515181722183471208654507935054901995279091997849 = (2046712075902378026463942913049524954428856505824966069963424135024961160129436243896856373690996572265625 : Int) * 3082305308752582191545027454098131371763478560110125199734480973097763218101515181722183471208654507935054901995279091997849 := rfl
  have hBridge19 : (q11EdgeS000G031082P01LogP4 * (q11EdgeS000G031082P01LogY ^ 2)) = q11EdgeS000G031082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P01LogY ^ 2) 4 q11EdgeS000G031082P01LogP4 q11EdgeS000G031082P01LogP5 q11EdgeS000G031082P01LogP4_exact hBridge19
theorem q11EdgeS000G031082P01LogP6_exact : (q11EdgeS000G031082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P01LogP6 := by
  have hBridge1 : q11EdgeS000G031082P01LogP6 = N3.frac (2361935873577169528509959682052151820537410744728944180634678300335631783487538138021100359293526979064221908190713047119140625) (15369183120146310312758548330554300130331535713392052314103145523092373020459898429146988600390956725732741205577247115151683846358876444432974059281) := rfl
  have hBridge2 : q11EdgeS000G031082P01LogP5 = N3.frac (2046712075902378026463942913049524954428856505824966069963424135024961160129436243896856373690996572265625) (3082305308752582191545027454098131371763478560110125199734480973097763218101515181722183471208654507935054901995279091997849) := rfl
  have hBridge3 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hInt4 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge8 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge10 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge9.trans hBridge8
  have hInt11 : (3082305308752582191545027454098131371763478560110125199734480973097763218101515181722183471208654507935054901995279091997849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15369183120146310312758548330554300130331535713392052314103145523092373020459898429146988600390956725732741205577247115151683846358876444432974059281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2046712075902378026463942913049524954428856505824966069963424135024961160129436243896856373690996572265625 : Int) * (1154014725073536295225 : Int) * (15369183120146310312758548330554300130331535713392052314103145523092373020459898429146988600390956725732741205577247115151683846358876444432974059281 : Int) = (2361935873577169528509959682052151820537410744728944180634678300335631783487538138021100359293526979064221908190713047119140625 : Int) * 3082305308752582191545027454098131371763478560110125199734480973097763218101515181722183471208654507935054901995279091997849 * 4986262417452170839597369 := rfl
  have hBridge15 : (q11EdgeS000G031082P01LogP5 * (q11EdgeS000G031082P01LogY ^ 2)) = N3.frac (2361935873577169528509959682052151820537410744728944180634678300335631783487538138021100359293526979064221908190713047119140625) (15369183120146310312758548330554300130331535713392052314103145523092373020459898429146988600390956725732741205577247115151683846358876444432974059281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15369183120146310312758548330554300130331535713392052314103145523092373020459898429146988600390956725732741205577247115151683846358876444432974059281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15369183120146310312758548330554300130331535713392052314103145523092373020459898429146988600390956725732741205577247115151683846358876444432974059281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2361935873577169528509959682052151820537410744728944180634678300335631783487538138021100359293526979064221908190713047119140625 : Int) * 15369183120146310312758548330554300130331535713392052314103145523092373020459898429146988600390956725732741205577247115151683846358876444432974059281 = (2361935873577169528509959682052151820537410744728944180634678300335631783487538138021100359293526979064221908190713047119140625 : Int) * 15369183120146310312758548330554300130331535713392052314103145523092373020459898429146988600390956725732741205577247115151683846358876444432974059281 := rfl
  have hBridge19 : (q11EdgeS000G031082P01LogP5 * (q11EdgeS000G031082P01LogY ^ 2)) = q11EdgeS000G031082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P01LogY ^ 2) 5 q11EdgeS000G031082P01LogP5 q11EdgeS000G031082P01LogP6 q11EdgeS000G031082P01LogP5_exact hBridge19
def q11EdgeS000G031082P01LogPositive : QI := ⟨((389425835373 : Rat) / 274877906944), ((778851670747 : Rat) / 549755813888)⟩
theorem q11EdgeS000G031082P01LogPositive_exact : logPos q11EdgeS000G031082P01LogArgument q11EdgeS000G031082P01LogK = q11EdgeS000G031082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082P01LogArgument q11EdgeS000G031082P01LogK q11EdgeS000G031082P01LogDown q11EdgeS000G031082P01LogUp q11EdgeS000G031082P01LogY q11EdgeS000G031082P01LogH0 q11EdgeS000G031082P01LogP6 q11EdgeS000G031082P01LogPositive
    q11EdgeS000G031082P01LogDown_exact q11EdgeS000G031082P01LogUp_exact q11EdgeS000G031082P01LogY_exact q11EdgeS000G031082P01LogH0_exact q11EdgeS000G031082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P01LogDown = N3.frac (1133482420011) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P01LogUp = N3.frac (283370605003) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G031082P01LogY = N3.frac (33970792235) (2232994047787) := rfl
  have hBridge7 : q11EdgeS000G031082P01LogH0 = N3.frac (2136202389196147147178399731718292087992744307076870820763566006675472080578041044481717550038417190963270387251516443198082332) (2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357) := rfl
  have hBridge8 : q11EdgeS000G031082P01LogP6 = N3.frac (2361935873577169528509959682052151820537410744728944180634678300335631783487538138021100359293526979064221908190713047119140625) (15369183120146310312758548330554300130331535713392052314103145523092373020459898429146988600390956725732741205577247115151683846358876444432974059281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1133482420011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1133482420010 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2232994047787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2232994047786 rfl
  have hInt15 : (0 : Int) * 2232994047787 ≤ (33970792235 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33970792235 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G031082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33970792235 : Int) * (2136202389196147147178399731718292087992744307076870820763566006675472080578041044481717550038417190963270387251516443198082332 : Int) * (4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959 : Int) = (72568487535292923399285383765981840070245855043187418826093024870481085119859811025390820148308286662465577841449257780568233850796292020 : Int) * 2232994047787 * 2136037578965539458740704025690005040632090642156316763415995314356749910144350020933473145547597573998993047082728410754509357 := rfl
  have hBridge21 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogH0) = N3.frac (72568487535292923399285383765981840070245855043187418826093024870481085119859811025390820148308286662465577841449257780568233850796292020) (4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (72568487535292923399285383765981840070245855043187418826093024870481085119859811025390820148308286662465577841449257780568233850796292020 : Int) * (4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959 : Int) = (145136975070585846798570767531963680140491710086374837652186049740962170239719622050781640296616573324931155682898515561136467701592584040 : Int) * 1 * 4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogH0)) = N3.frac (145136975070585846798570767531963680140491710086374837652186049740962170239719622050781640296616573324931155682898515561136467701592584040) (4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15369183120146310312758548330554300130331535713392052314103145523092373020459898429146988600390956725732741205577247115151683846358876444432974059281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34319294426635143812959692786630517937427877586943269600944443268239145512464059961611816896388548269703505768197263335570927010569808913111793126648648684861147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33970792235 : Int) * (2361935873577169528509959682052151820537410744728944180634678300335631783487538138021100359293526979064221908190713047119140625 : Int) * (34319294426635143812959692786630517937427877586943269600944443268239145512464059961611816896388548269703505768197263335570927010569808913111793126648648684861147 : Int) = (80236832833683252292384749487220307930153386454043584151252966976764678084317661798353554351644256386157877165081957680188091463623046875 : Int) * 2232994047787 * 15369183120146310312758548330554300130331535713392052314103145523092373020459898429146988600390956725732741205577247115151683846358876444432974059281 := rfl
  have hBridge31 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogP6) = N3.frac (80236832833683252292384749487220307930153386454043584151252966976764678084317661798353554351644256386157877165081957680188091463623046875) (34319294426635143812959692786630517937427877586943269600944443268239145512464059961611816896388548269703505768197263335570927010569808913111793126648648684861147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2232994047787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (33970792235 : Int) * (33970792235 : Int) * (4986262417452170839597369 : Int) = (1154014725073536295225 : Int) * 2232994047787 * 2232994047787 := rfl
  have hBridge36 : (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) = N3.frac (1154014725073536295225) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G031082P01LogY ^ 2) = (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogY) := pow_two q11EdgeS000G031082P01LogY
  have hBridge38 : (q11EdgeS000G031082P01LogY ^ 2) = N3.frac (1154014725073536295225) (4986262417452170839597369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4986262417452170839597369 - (1154014725073536295225 : Int) * 1) * (4986262417452170839597369 : Int) = (4985108402727097303302144 : Int) * 1 * 4986262417452170839597369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G031082P01LogY ^ 2)) = N3.frac (4985108402727097303302144) (4986262417452170839597369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34319294426635143812959692786630517937427877586943269600944443268239145512464059961611816896388548269703505768197263335570927010569808913111793126648648684861147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4986262417452170839597369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34311351609389133715616149380733534530012764069799307064503568256865397624729565200009986714389062975830092901713397536180917136303580032387065033771153696489472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4985108402727097303302144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (80236832833683252292384749487220307930153386454043584151252966976764678084317661798353554351644256386157877165081957680188091463623046875 : Int) * 4986262417452170839597369 * (34311351609389133715616149380733534530012764069799307064503568256865397624729565200009986714389062975830092901713397536180917136303580032387065033771153696489472 : Int) = (80236832833683252292384749487220307930153386454043584151252966976764678084317661798353554351644256386157877165081957680188091463623046875 : Int) * 34319294426635143812959692786630517937427877586943269600944443268239145512464059961611816896388548269703505768197263335570927010569808913111793126648648684861147 * (4985108402727097303302144 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogP6) / ((1 : Rat) - (q11EdgeS000G031082P01LogY ^ 2))) = N3.frac (80236832833683252292384749487220307930153386454043584151252966976764678084317661798353554351644256386157877165081957680188091463623046875) (34311351609389133715616149380733534530012764069799307064503568256865397624729565200009986714389062975830092901713397536180917136303580032387065033771153696489472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34311351609389133715616149380733534530012764069799307064503568256865397624729565200009986714389062975830092901713397536180917136303580032387065033771153696489472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17155675804694566857808074690366767265006382034899653532251784128432698812364782600004993357194531487915046450856698768090458568151790016193532516885576848244736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (80236832833683252292384749487220307930153386454043584151252966976764678084317661798353554351644256386157877165081957680188091463623046875 : Int) * (17155675804694566857808074690366767265006382034899653532251784128432698812364782600004993357194531487915046450856698768090458568151790016193532516885576848244736 : Int) = (80236832833683252292384749487220307930153386454043584151252966976764678084317661798353554351644256386157877165081957680188091463623046875 : Int) * 1 * 34311351609389133715616149380733534530012764069799307064503568256865397624729565200009986714389062975830092901713397536180917136303580032387065033771153696489472 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogP6) / ((1 : Rat) - (q11EdgeS000G031082P01LogY ^ 2)))) = N3.frac (80236832833683252292384749487220307930153386454043584151252966976764678084317661798353554351644256386157877165081957680188091463623046875) (17155675804694566857808074690366767265006382034899653532251784128432698812364782600004993357194531487915046450856698768090458568151790016193532516885576848244736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G031082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G031082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G031082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G031082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((283370605003 : Int) * 1099511627776 - (1133482420011 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G031082P01LogUp - q11EdgeS000G031082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133482420011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1133482420011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1133482420011 : Int) = (1 : Int) * 1099511627776 * (1133482420011 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G031082P01LogUp - q11EdgeS000G031082P01LogDown) / q11EdgeS000G031082P01LogDown) = N3.frac (1) (1133482420011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17155675804694566857808074690366767265006382034899653532251784128432698812364782600004993357194531487915046450856698768090458568151790016193532516885576848244736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((145136975070585846798570767531963680140491710086374837652186049740962170239719622050781640296616573324931155682898515561136467701592584040 : Int) * 17155675804694566857808074690366767265006382034899653532251784128432698812364782600004993357194531487915046450856698768090458568151790016193532516885576848244736 - (80236832833683252292384749487220307930153386454043584151252966976764678084317661798353554351644256386157877165081957680188091463623046875 : Int) * 4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959) * (3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016 : Int) = (120587258995128458520163699432968756643627773868238313204089534398923350297834424969441084083398782126968043442582693764365761329986593708638159490457708714868835 : Int) * 4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959 * 17155675804694566857808074690366767265006382034899653532251784128432698812364782600004993357194531487915046450856698768090458568151790016193532516885576848244736 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogP6) / ((1 : Rat) - (q11EdgeS000G031082P01LogY ^ 2))))) = N3.frac (120587258995128458520163699432968756643627773868238313204089534398923350297834424969441084083398782126968043442582693764365761329986593708638159490457708714868835) (3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G031082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1889687114183638069226105334031449908359753727942380888915139262041069710567600622463776333576172243932903161119412143434951748487025973196366315555843473408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((120587258995128458520163699432968756643627773868238313204089534398923350297834424969441084083398782126968043442582693764365761329986593708638159490457708714868835 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016) * (1889687114183638069226105334031449908359753727942380888915139262041069710567600622463776333576172243932903161119412143434951748487025973196366315555843473408000000000000000000000 : Int) = (2677163076568437608344250657666110389445855027121208538862013323694513882495799912031146106974332922564436031832527715738457010257349026645980862961003550445595556706603805075647 : Int) * 3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogP6) / ((1 : Rat) - (q11EdgeS000G031082P01LogY ^ 2))))) + ((q11EdgeS000G031082P01LogK : Rat) * L2.lo)) = N3.frac (2677163076568437608344250657666110389445855027121208538862013323694513882495799912031146106974332922564436031832527715738457010257349026645980862961003550445595556706603805075647) (1889687114183638069226105334031449908359753727942380888915139262041069710567600622463776333576172243932903161119412143434951748487025973196366315555843473408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17155675804694566857808074690366767265006382034899653532251784128432698812364782600004993357194531487915046450856698768090458568151790016193532516885576848244736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((145136975070585846798570767531963680140491710086374837652186049740962170239719622050781640296616573324931155682898515561136467701592584040 : Int) * 17155675804694566857808074690366767265006382034899653532251784128432698812364782600004993357194531487915046450856698768090458568151790016193532516885576848244736 + (80236832833683252292384749487220307930153386454043584151252966976764678084317661798353554351644256386157877165081957680188091463623046875 : Int) * 4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959) * (3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016 : Int) = (120587258995128458520200768849737918306186855622501408986353265263465118433712303840184349364673736886718882784693153410816166269236861573086406388713902562525085 : Int) * 4769759199679403604157473759983650391349485488076917911531246214346904496018880686712374383516793303437352748867330785786697431850596642959 * 17155675804694566857808074690366767265006382034899653532251784128432698812364782600004993357194531487915046450856698768090458568151790016193532516885576848244736 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogP6) / ((1 : Rat) - (q11EdgeS000G031082P01LogY ^ 2))))) = N3.frac (120587258995128458520200768849737918306186855622501408986353265263465118433712303840184349364673736886718882784693153410816166269236861573086406388713902562525085) (3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133482420011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((120587258995128458520200768849737918306186855622501408986353265263465118433712303840184349364673736886718882784693153410816166269236861573086406388713902562525085 : Int) * 1133482420011 + (1 : Int) * 3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016) * (3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016 : Int) = (120587258998624728988026803565836628396103942671127523798550293165332352357593905684960704308324837854947198723689246755447784277602574145100571950671670015344541 : Int) * 3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016 * 1133482420011 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogP6) / ((1 : Rat) - (q11EdgeS000G031082P01LogY ^ 2))))) + ((q11EdgeS000G031082P01LogUp - q11EdgeS000G031082P01LogDown) / q11EdgeS000G031082P01LogDown)) = N3.frac (120587258998624728988026803565836628396103942671127523798550293165332352357593905684960704308324837854947198723689246755447784277602574145100571950671670015344541) (3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G031082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1889687114183638069226105334031449908359753727942380888915139262041069710567600622463776333576172243932903161119412143434951748487025973196366315555843473408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((120587258998624728988026803565836628396103942671127523798550293165332352357593905684960704308324837854947198723689246755447784277602574145100571950671670015344541 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016) * (1889687114183638069226105334031449908359753727942380888915139262041069710567600622463776333576172243932903161119412143434951748487025973196366315555843473408000000000000000000000 : Int) = (2677163076570104760022235384741037128967255240033691113835545860805096540305848876046561073117101107841030891056909365966241536323133373830791598815486243301410069923958167803713 : Int) * 3962961110884444944153665253474723238216474250061819965950162133667953425656264780601153465511936773708375730147897415428895929243063493740706011400568251944534016 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogP6) / ((1 : Rat) - (q11EdgeS000G031082P01LogY ^ 2))))) + ((q11EdgeS000G031082P01LogUp - q11EdgeS000G031082P01LogDown) / q11EdgeS000G031082P01LogDown)) + ((q11EdgeS000G031082P01LogK : Rat) * L2.hi)) = N3.frac (2677163076570104760022235384741037128967255240033691113835545860805096540305848876046561073117101107841030891056909365966241536323133373830791598815486243301410069923958167803713) (1889687114183638069226105334031449908359753727942380888915139262041069710567600622463776333576172243932903161119412143434951748487025973196366315555843473408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1889687114183638069226105334031449908359753727942380888915139262041069710567600622463776333576172243932903161119412143434951748487025973196366315555843473408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1557703341492 : Int) * 1889687114183638069226105334031449908359753727942380888915139262041069710567600622463776333576172243932903161119412143434951748487025973196366315555843473408000000000000000000000 ≤ (2677163076568437608344250657666110389445855027121208538862013323694513882495799912031146106974332922564436031832527715738457010257349026645980862961003550445595556706603805075647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1339390869039907483469221740511784620102027511209132880057664814725761195799509949722279455343443687450749900879551868627843096718578708588323106790855639494863367440043786371072 rfl
  have hInt114 : (2677163076568437608344250657666110389445855027121208538862013323694513882495799912031146106974332922564436031832527715738457010257349026645980862961003550445595556706603805075647 : Int) * 1099511627776 < ((1557703341492 : Int)+1) * 1889687114183638069226105334031449908359753727942380888915139262041069710567600622463776333576172243932903161119412143434951748487025973196366315555843473408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 550296245143730585756883593519665288257726216733248008857474447315308514768090672741496878232728556482153260239860274807108651768447264608043208764987833913136632559956213628927 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogP6) / ((1 : Rat) - (q11EdgeS000G031082P01LogY ^ 2))))) + ((q11EdgeS000G031082P01LogK : Rat) * L2.lo))) = N3.frac (1557703341492) 1099511627776 := root129_rdn_cert (1557703341492 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1889687114183638069226105334031449908359753727942380888915139262041069710567600622463776333576172243932903161119412143434951748487025973196366315555843473408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1557703341494 : Int)-1) * 1889687114183638069226105334031449908359753727942380888915139262041069710567600622463776333576172243932903161119412143434951748487025973196366315555843473408000000000000000000000 < (2677163076570104760022235384741037128967255240033691113835545860805096540305848876046561073117101107841030891056909365966241536323133373830791598815486243301410069923958167803713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1282756410066746463662914893603433997898963621651471986498391357208027320083267907005478525861641903791283808776585161968140179584328017234588679551473660025225622791035486732287 rfl
  have hInt118 : (2677163076570104760022235384741037128967255240033691113835545860805096540305848876046561073117101107841030891056909365966241536323133373830791598815486243301410069923958167803713 : Int) * 1099511627776 ≤ (1557703341494 : Int) * 1889687114183638069226105334031449908359753727942380888915139262041069710567600622463776333576172243932903161119412143434951748487025973196366315555843473408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 606930704116891605563190440428015910460790106290908902416747904833042390484332715458297807714530340141619352342826981466811568902697955961777636004369813382774377208964513267712 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogP6) / ((1 : Rat) - (q11EdgeS000G031082P01LogY ^ 2))))) + ((q11EdgeS000G031082P01LogUp - q11EdgeS000G031082P01LogDown) / q11EdgeS000G031082P01LogDown)) + ((q11EdgeS000G031082P01LogK : Rat) * L2.hi))) = N3.frac (1557703341494) 1099511627776 := root129_rup_cert (1557703341494 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G031082P01LogPositive.lo = N3.frac (389425835373) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G031082P01LogPositive.hi = N3.frac (778851670747) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1557703341492 : Int) * 274877906944 = (389425835373 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogP6) / ((1 : Rat) - (q11EdgeS000G031082P01LogY ^ 2))))) + ((q11EdgeS000G031082P01LogK : Rat) * L2.lo))) = q11EdgeS000G031082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1557703341494 : Int) * 549755813888 = (778851670747 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G031082P01LogY * q11EdgeS000G031082P01LogP6) / ((1 : Rat) - (q11EdgeS000G031082P01LogY ^ 2))))) + ((q11EdgeS000G031082P01LogUp - q11EdgeS000G031082P01LogDown) / q11EdgeS000G031082P01LogDown)) + ((q11EdgeS000G031082P01LogK : Rat) * L2.hi))) = q11EdgeS000G031082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G031082P01LogValue : QI := ⟨((389425835373 : Rat) / 274877906944), ((778851670747 : Rat) / 549755813888)⟩
theorem q11EdgeS000G031082P01LogValue_exact : logI q11EdgeS000G031082P01LogArgument = q11EdgeS000G031082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082P01LogArgument q11EdgeS000G031082P01LogK q11EdgeS000G031082P01LogPositive q11EdgeS000G031082P01LogValue q11EdgeS000G031082P01LogK_exact q11EdgeS000G031082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P01LogArgument = N3.frac (25802514375700774240432850332696704949911569) (6257301410475132154537379778496252506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6257301410475132154537379778496252506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6257301410475132154537379778496252506249999 rfl
  have hInt7 : (0 : Int) * 6257301410475132154537379778496252506250000 < (25802514375700774240432850332696704949911569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25802514375700774240432850332696704949911568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P01LogPositive.lo = N3.frac (389425835373) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G031082P01LogPositive.hi = N3.frac (778851670747) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G031082P01LogValue.lo = N3.frac (389425835373) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G031082P01LogValue.hi = N3.frac (778851670747) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (389425835373 : Int) * 274877906944 = (389425835373 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G031082P01LogPositive.lo = q11EdgeS000G031082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (778851670747 : Int) * 549755813888 = (778851670747 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G031082P01LogPositive.hi = q11EdgeS000G031082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082P01AtanMagnitude : Rat := ((5077733283702747896087 : Rat) / 138344046775000000000)
def q11EdgeS000G031082P01AtanReduced : Rat := ((138344046775000000000 : Rat) / 5077733283702747896087)
def q11EdgeS000G031082P01AtanRatio : Rat := ((138344046775000000000 : Rat) / 5077733283702747896087)
def q11EdgeS000G031082P01AtanDown : Rat := ((29956454891 : Rat) / 1099511627776)
def q11EdgeS000G031082P01AtanUp : Rat := ((7489113723 : Rat) / 274877906944)
def q11EdgeS000G031082P01AtanIndex : Nat := 0
theorem q11EdgeS000G031082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082P01AtanArgument = q11EdgeS000G031082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082P01AtanArgument = N3.frac (5077733283702747896087) (138344046775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (138344046775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138344046774999999999 rfl
  have hInt5 : (0 : Int) * 138344046775000000000 ≤ (5077733283702747896087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077733283702747896087 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082P01AtanMagnitude = N3.frac (5077733283702747896087) (138344046775000000000) := rfl
  have hInt8 : (138344046775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (138344046775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5077733283702747896087 : Int) * 138344046775000000000 = (5077733283702747896087 : Int) * 138344046775000000000 := rfl
  have hBridge11 : q11EdgeS000G031082P01AtanArgument = q11EdgeS000G031082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082P01AtanMagnitude = q11EdgeS000G031082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G031082P01AtanMagnitude = N3.frac (5077733283702747896087) (138344046775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (138344046775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138344046774999999999 rfl
  have hInt5 : (1 : Int) * 138344046775000000000 < (5077733283702747896087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4939389236927747896086 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (138344046775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5077733283702747896087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5077733283702747896087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 138344046775000000000 * (5077733283702747896087 : Int) = (138344046775000000000 : Int) * 1 * (5077733283702747896087 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082P01AtanMagnitude) = N3.frac (138344046775000000000) (5077733283702747896087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082P01AtanReduced = N3.frac (138344046775000000000) (5077733283702747896087) := rfl
  have hInt14 : (5077733283702747896087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5077733283702747896087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (138344046775000000000 : Int) * 5077733283702747896087 = (138344046775000000000 : Int) * 5077733283702747896087 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082P01AtanMagnitude) = q11EdgeS000G031082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082P01AtanIndex_exact : atIdx q11EdgeS000G031082P01AtanReduced = q11EdgeS000G031082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G031082P01AtanReduced = N3.frac (138344046775000000000) (5077733283702747896087) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5077733283702747896087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5077733283702747896086 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (138344046775000000000 : Int) * 8 < (1 : Int) * 5077733283702747896087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3970980909502747896086 rfl
  have hBridge13 : q11EdgeS000G031082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082P01AtanIndex]
theorem q11EdgeS000G031082P01AtanRatio_exact : (q11EdgeS000G031082P01AtanReduced - (q11EdgeS000G031082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082P01AtanReduced * ((q11EdgeS000G031082P01AtanIndex : Rat) / 4)) = q11EdgeS000G031082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G031082P01AtanReduced = N3.frac (138344046775000000000) (5077733283702747896087) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5077733283702747896087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5077733283702747896087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((138344046775000000000 : Int) * 1 - (0 : Int) * 5077733283702747896087) * (5077733283702747896087 : Int) = (138344046775000000000 : Int) * 5077733283702747896087 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082P01AtanReduced - ((q11EdgeS000G031082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (138344046775000000000) (5077733283702747896087) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5077733283702747896087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138344046775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5077733283702747896087 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082P01AtanReduced * ((q11EdgeS000G031082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082P01AtanReduced * ((q11EdgeS000G031082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5077733283702747896087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5077733283702747896087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (138344046775000000000 : Int) * 1 * (5077733283702747896087 : Int) = (138344046775000000000 : Int) * 5077733283702747896087 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P01AtanReduced - ((q11EdgeS000G031082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P01AtanReduced * ((q11EdgeS000G031082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (138344046775000000000) (5077733283702747896087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082P01AtanRatio = N3.frac (138344046775000000000) (5077733283702747896087) := rfl
  have hInt35 : (5077733283702747896087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5077733283702747896087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (138344046775000000000 : Int) * 5077733283702747896087 = (138344046775000000000 : Int) * 5077733283702747896087 := rfl
  have hBridge38 : ((q11EdgeS000G031082P01AtanReduced - ((q11EdgeS000G031082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P01AtanReduced * ((q11EdgeS000G031082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082P01AtanDown_exact : rdn q11EdgeS000G031082P01AtanRatio = q11EdgeS000G031082P01AtanDown := by
  have hBridge1 : q11EdgeS000G031082P01AtanRatio = N3.frac (138344046775000000000) (5077733283702747896087) := rfl
  have hInt2 : 0 < (5077733283702747896087 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29956454891 : Int) * 5077733283702747896087 ≤ (138344046775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 928660420524629088483 rfl
  have hInt4 : (138344046775000000000 : Int) * 1099511627776 < ((29956454891 : Int)+1) * 5077733283702747896087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4149072863178118807603 rfl
  have hBridge5 : (rdn q11EdgeS000G031082P01AtanRatio) = N3.frac (29956454891) 1099511627776 := root129_rdn_cert (29956454891 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29956454891 : Int) * 1099511627776 = (29956454891 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082P01AtanRatio) = q11EdgeS000G031082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082P01AtanUp_exact : rup q11EdgeS000G031082P01AtanRatio = q11EdgeS000G031082P01AtanUp := by
  have hBridge1 : q11EdgeS000G031082P01AtanRatio = N3.frac (138344046775000000000) (5077733283702747896087) := rfl
  have hInt2 : 0 < (5077733283702747896087 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29956454892 : Int)-1) * 5077733283702747896087 < (138344046775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 928660420524629088482 rfl
  have hInt4 : (138344046775000000000 : Int) * 1099511627776 ≤ (29956454892 : Int) * 5077733283702747896087 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4149072863178118807604 rfl
  have hBridge5 : (rup q11EdgeS000G031082P01AtanRatio) = N3.frac (29956454892) 1099511627776 := root129_rup_cert (29956454892 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P01AtanUp = N3.frac (7489113723) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29956454892 : Int) * 274877906944 = (7489113723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082P01AtanRatio) = q11EdgeS000G031082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082P01AtanH0 : Rat := ((813207535963836285859058201792294598869630620025994740408310551744615106431726014600371537304145562871951349944023953964503 : Rat) / (315 * 2 ^ 400))
def q11EdgeS000G031082P01AtanH1 : Rat := ((224178802088539624404867187692177168652957878141908163732312092612997693299399962303019951679496177 : Rat) / (315 * 2 ^ 320))
def q11EdgeS000G031082P01AtanH2 : Rat := ((111252380025184506649303685257836371216270946904727382687844856447020281863 : Rat) / (315 * 2 ^ 240))
def q11EdgeS000G031082P01AtanH3 : Rat := ((13145925209461830510055637348480749993665812411405 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G031082P01AtanH4 : Rat := ((1208191592095835660124637 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G031082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P01AtanP1 : Rat := ((897389189636517821881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G031082P01AtanP2 : Rat := ((805307357676486145328829026590132442378161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G031082P01AtanP3 : Rat := ((722674117113627311579354384765758262389727665851290779442340841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G031082P01AtanP4 : Rat := ((648519940327883988941387903438222145135274169556841562983369910149585512941329741921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G031082P01AtanP5 : Rat := ((581974783713962706786097868811462601694402293175786714115220614848125703578297747276432837140358776773401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G031082P01AtanP6 : Rat := ((522257879545960723138298776818096891265537957189169881459256029631879147137101593885873752372439671357680729432475697616587281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G031082P01AtanH6_exact : hsum (-q11EdgeS000G031082P01AtanDown ^ 2) 6 0 = q11EdgeS000G031082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29956454891 : Int) * (29956454891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01AtanDown ^ 2) = (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) := pow_two q11EdgeS000G031082P01AtanDown
  have hBridge8 : (q11EdgeS000G031082P01AtanDown ^ 2) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P01AtanDown ^ 2)) = N3.frac (-897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082P01AtanH5_exact : hsum (-q11EdgeS000G031082P01AtanDown ^ 2) 5 1 = q11EdgeS000G031082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29956454891 : Int) * (29956454891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01AtanDown ^ 2) = (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) := pow_two q11EdgeS000G031082P01AtanDown
  have hBridge8 : (q11EdgeS000G031082P01AtanDown ^ 2) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P01AtanDown ^ 2)) = N3.frac (-897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-897389189636517821881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH6)) = q11EdgeS000G031082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P01AtanDown ^ 2) 5 0 q11EdgeS000G031082P01AtanH6 q11EdgeS000G031082P01AtanH5 q11EdgeS000G031082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2b4cf435e1626f8f : q11EdgeS000G031082P01AtanH4 = N3.frac (1208191592095835660124637) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanH4_exact : hsum (-q11EdgeS000G031082P01AtanDown ^ 2) 4 2 = q11EdgeS000G031082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29956454891 : Int) * (29956454891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01AtanDown ^ 2) = (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) := pow_two q11EdgeS000G031082P01AtanDown
  have hBridge8 : (q11EdgeS000G031082P01AtanDown ^ 2) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P01AtanDown ^ 2)) = N3.frac (-897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P01AtanH4 = N3.frac (1208191592095835660124637) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b4cf435e1626f8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-897389189636517821881 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-81580835421501620171 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH5) = N3.frac (-81580835421501620171) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-81580835421501620171 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208191592095835660124637 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH5)) = N3.frac (1208191592095835660124637) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208191592095835660124637 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208191592095835660124637 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH5)) = q11EdgeS000G031082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P01AtanDown ^ 2) 4 1 q11EdgeS000G031082P01AtanH5 q11EdgeS000G031082P01AtanH4 q11EdgeS000G031082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e65966679290d1b1 : q11EdgeS000G031082P01AtanH3 = N3.frac (13145925209461830510055637348480749993665812411405) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanH3_exact : hsum (-q11EdgeS000G031082P01AtanDown ^ 2) 3 3 = q11EdgeS000G031082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29956454891 : Int) * (29956454891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01AtanDown ^ 2) = (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) := pow_two q11EdgeS000G031082P01AtanDown
  have hBridge8 : (q11EdgeS000G031082P01AtanDown ^ 2) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P01AtanDown ^ 2)) = N3.frac (-897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P01AtanH3 = N3.frac (13145925209461830510055637348480749993665812411405) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e65966679290d1b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P01AtanH4 = N3.frac (1208191592095835660124637) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b4cf435e1626f8f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-897389189636517821881 : Int) * (1208191592095835660124637 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1084218073756536253932306566542454748225782197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH4) = N3.frac (-1084218073756536253932306566542454748225782197) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1084218073756536253932306566542454748225782197 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13145925209461830510055637348480749993665812411405 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH4)) = N3.frac (13145925209461830510055637348480749993665812411405) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13145925209461830510055637348480749993665812411405 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13145925209461830510055637348480749993665812411405 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH4)) = q11EdgeS000G031082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P01AtanDown ^ 2) 3 2 q11EdgeS000G031082P01AtanH4 q11EdgeS000G031082P01AtanH3 q11EdgeS000G031082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ef39028858678585 : q11EdgeS000G031082P01AtanH2 = N3.frac (111252380025184506649303685257836371216270946904727382687844856447020281863) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanH2_exact : hsum (-q11EdgeS000G031082P01AtanDown ^ 2) 2 4 = q11EdgeS000G031082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29956454891 : Int) * (29956454891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01AtanDown ^ 2) = (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) := pow_two q11EdgeS000G031082P01AtanDown
  have hBridge8 : (q11EdgeS000G031082P01AtanDown ^ 2) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P01AtanDown ^ 2)) = N3.frac (-897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P01AtanH2 = N3.frac (111252380025184506649303685257836371216270946904727382687844856447020281863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef39028858678585
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P01AtanH3 = N3.frac (13145925209461830510055637348480749993665812411405) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e65966679290d1b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-897389189636517821881 : Int) * (13145925209461830510055637348480749993665812411405 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-11797011170741222888811457793499056172107719687322334763266846882952805 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH3) = N3.frac (-11797011170741222888811457793499056172107719687322334763266846882952805) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-11797011170741222888811457793499056172107719687322334763266846882952805 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111252380025184506649303685257836371216270946904727382687844856447020281863 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH3)) = N3.frac (111252380025184506649303685257836371216270946904727382687844856447020281863) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111252380025184506649303685257836371216270946904727382687844856447020281863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111252380025184506649303685257836371216270946904727382687844856447020281863 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH3)) = q11EdgeS000G031082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P01AtanDown ^ 2) 2 3 q11EdgeS000G031082P01AtanH3 q11EdgeS000G031082P01AtanH2 q11EdgeS000G031082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6a62bc6e9da01504 : q11EdgeS000G031082P01AtanH1 = N3.frac (224178802088539624404867187692177168652957878141908163732312092612997693299399962303019951679496177) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanH1_exact : hsum (-q11EdgeS000G031082P01AtanDown ^ 2) 1 5 = q11EdgeS000G031082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29956454891 : Int) * (29956454891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01AtanDown ^ 2) = (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) := pow_two q11EdgeS000G031082P01AtanDown
  have hBridge8 : (q11EdgeS000G031082P01AtanDown ^ 2) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P01AtanDown ^ 2)) = N3.frac (-897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P01AtanH1 = N3.frac (224178802088539624404867187692177168652957878141908163732312092612997693299399962303019951679496177) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a62bc6e9da01504
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P01AtanH2 = N3.frac (111252380025184506649303685257836371216270946904727382687844856447020281863) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef39028858678585
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-897389189636517821881 : Int) * (111252380025184506649303685257836371216270946904727382687844856447020281863 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-99836683155934246610091455625803380326096705540377112127276208335377907567295449391067448844303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH2) = N3.frac (-99836683155934246610091455625803380326096705540377112127276208335377907567295449391067448844303) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-99836683155934246610091455625803380326096705540377112127276208335377907567295449391067448844303 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224178802088539624404867187692177168652957878141908163732312092612997693299399962303019951679496177 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH2)) = N3.frac (224178802088539624404867187692177168652957878141908163732312092612997693299399962303019951679496177) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224178802088539624404867187692177168652957878141908163732312092612997693299399962303019951679496177 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224178802088539624404867187692177168652957878141908163732312092612997693299399962303019951679496177 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH2)) = q11EdgeS000G031082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P01AtanDown ^ 2) 1 4 q11EdgeS000G031082P01AtanH2 q11EdgeS000G031082P01AtanH1 q11EdgeS000G031082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e8167f2fa2146f44 : q11EdgeS000G031082P01AtanH0 = N3.frac (813207535963836285859058201792294598869630620025994740408310551744615106431726014600371537304145562871951349944023953964503) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanH0_exact : hsum (-q11EdgeS000G031082P01AtanDown ^ 2) 0 6 = q11EdgeS000G031082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29956454891 : Int) * (29956454891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P01AtanDown ^ 2) = (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) := pow_two q11EdgeS000G031082P01AtanDown
  have hBridge8 : (q11EdgeS000G031082P01AtanDown ^ 2) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P01AtanDown ^ 2)) = N3.frac (-897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P01AtanH0 = N3.frac (813207535963836285859058201792294598869630620025994740408310551744615106431726014600371537304145562871951349944023953964503) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e8167f2fa2146f44
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P01AtanH1 = N3.frac (224178802088539624404867187692177168652957878141908163732312092612997693299399962303019951679496177) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a62bc6e9da01504
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-897389189636517821881 : Int) * (224178802088539624404867187692177168652957878141908163732312092612997693299399962303019951679496177 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-201175633539919882556337388654141544226704715210666133347145565688894503578961707966748979097854030358149227391506448937 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH1) = N3.frac (-201175633539919882556337388654141544226704715210666133347145565688894503578961707966748979097854030358149227391506448937) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-201175633539919882556337388654141544226704715210666133347145565688894503578961707966748979097854030358149227391506448937 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813207535963836285859058201792294598869630620025994740408310551744615106431726014600371537304145562871951349944023953964503 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH1)) = N3.frac (813207535963836285859058201792294598869630620025994740408310551744615106431726014600371537304145562871951349944023953964503) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813207535963836285859058201792294598869630620025994740408310551744615106431726014600371537304145562871951349944023953964503 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813207535963836285859058201792294598869630620025994740408310551744615106431726014600371537304145562871951349944023953964503 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P01AtanDown ^ 2)) * q11EdgeS000G031082P01AtanH1)) = q11EdgeS000G031082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P01AtanDown ^ 2) 0 5 q11EdgeS000G031082P01AtanH1 q11EdgeS000G031082P01AtanH0 q11EdgeS000G031082P01AtanH1_exact hBridge33
theorem q11EdgeS000G031082P01AtanP0_exact : (q11EdgeS000G031082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G031082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8bbbeda97ac1de38 : q11EdgeS000G031082P01AtanP1 = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanP1_exact : (q11EdgeS000G031082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G031082P01AtanP1 = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8bbbeda97ac1de38
  have hBridge2 : q11EdgeS000G031082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29956454891 : Int) * (29956454891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P01AtanDown ^ 2) = (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) := pow_two q11EdgeS000G031082P01AtanDown
  have hBridge10 : (q11EdgeS000G031082P01AtanDown ^ 2) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (897389189636517821881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P01AtanP0 * (q11EdgeS000G031082P01AtanDown ^ 2)) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (897389189636517821881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (897389189636517821881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P01AtanP0 * (q11EdgeS000G031082P01AtanDown ^ 2)) = q11EdgeS000G031082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P01AtanDown ^ 2) 0 q11EdgeS000G031082P01AtanP0 q11EdgeS000G031082P01AtanP1 q11EdgeS000G031082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_eefb8081404ea7ee : q11EdgeS000G031082P01AtanP2 = N3.frac (805307357676486145328829026590132442378161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanP2_exact : (q11EdgeS000G031082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G031082P01AtanP2 = N3.frac (805307357676486145328829026590132442378161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eefb8081404ea7ee
  have hBridge2 : q11EdgeS000G031082P01AtanP1 = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8bbbeda97ac1de38
  have hBridge3 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29956454891 : Int) * (29956454891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P01AtanDown ^ 2) = (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) := pow_two q11EdgeS000G031082P01AtanDown
  have hBridge10 : (q11EdgeS000G031082P01AtanDown ^ 2) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (897389189636517821881 : Int) * (897389189636517821881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (805307357676486145328829026590132442378161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P01AtanP1 * (q11EdgeS000G031082P01AtanDown ^ 2)) = N3.frac (805307357676486145328829026590132442378161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (805307357676486145328829026590132442378161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (805307357676486145328829026590132442378161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P01AtanP1 * (q11EdgeS000G031082P01AtanDown ^ 2)) = q11EdgeS000G031082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P01AtanDown ^ 2) 1 q11EdgeS000G031082P01AtanP1 q11EdgeS000G031082P01AtanP2 q11EdgeS000G031082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2093c9e2f53c9b39 : q11EdgeS000G031082P01AtanP3 = N3.frac (722674117113627311579354384765758262389727665851290779442340841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanP3_exact : (q11EdgeS000G031082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G031082P01AtanP3 = N3.frac (722674117113627311579354384765758262389727665851290779442340841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2093c9e2f53c9b39
  have hBridge2 : q11EdgeS000G031082P01AtanP2 = N3.frac (805307357676486145328829026590132442378161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eefb8081404ea7ee
  have hBridge3 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29956454891 : Int) * (29956454891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P01AtanDown ^ 2) = (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) := pow_two q11EdgeS000G031082P01AtanDown
  have hBridge10 : (q11EdgeS000G031082P01AtanDown ^ 2) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (805307357676486145328829026590132442378161 : Int) * (897389189636517821881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (722674117113627311579354384765758262389727665851290779442340841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P01AtanP2 * (q11EdgeS000G031082P01AtanDown ^ 2)) = N3.frac (722674117113627311579354384765758262389727665851290779442340841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (722674117113627311579354384765758262389727665851290779442340841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (722674117113627311579354384765758262389727665851290779442340841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P01AtanP2 * (q11EdgeS000G031082P01AtanDown ^ 2)) = q11EdgeS000G031082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P01AtanDown ^ 2) 2 q11EdgeS000G031082P01AtanP2 q11EdgeS000G031082P01AtanP3 q11EdgeS000G031082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_57ddf25d02bdaac6 : q11EdgeS000G031082P01AtanP4 = N3.frac (648519940327883988941387903438222145135274169556841562983369910149585512941329741921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanP4_exact : (q11EdgeS000G031082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G031082P01AtanP4 = N3.frac (648519940327883988941387903438222145135274169556841562983369910149585512941329741921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57ddf25d02bdaac6
  have hBridge2 : q11EdgeS000G031082P01AtanP3 = N3.frac (722674117113627311579354384765758262389727665851290779442340841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2093c9e2f53c9b39
  have hBridge3 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29956454891 : Int) * (29956454891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P01AtanDown ^ 2) = (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) := pow_two q11EdgeS000G031082P01AtanDown
  have hBridge10 : (q11EdgeS000G031082P01AtanDown ^ 2) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (722674117113627311579354384765758262389727665851290779442340841 : Int) * (897389189636517821881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (648519940327883988941387903438222145135274169556841562983369910149585512941329741921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P01AtanP3 * (q11EdgeS000G031082P01AtanDown ^ 2)) = N3.frac (648519940327883988941387903438222145135274169556841562983369910149585512941329741921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (648519940327883988941387903438222145135274169556841562983369910149585512941329741921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (648519940327883988941387903438222145135274169556841562983369910149585512941329741921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P01AtanP3 * (q11EdgeS000G031082P01AtanDown ^ 2)) = q11EdgeS000G031082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P01AtanDown ^ 2) 3 q11EdgeS000G031082P01AtanP3 q11EdgeS000G031082P01AtanP4 q11EdgeS000G031082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a2a19619f543a06 : q11EdgeS000G031082P01AtanP5 = N3.frac (581974783713962706786097868811462601694402293175786714115220614848125703578297747276432837140358776773401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanP5_exact : (q11EdgeS000G031082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G031082P01AtanP5 = N3.frac (581974783713962706786097868811462601694402293175786714115220614848125703578297747276432837140358776773401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a2a19619f543a06
  have hBridge2 : q11EdgeS000G031082P01AtanP4 = N3.frac (648519940327883988941387903438222145135274169556841562983369910149585512941329741921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57ddf25d02bdaac6
  have hBridge3 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29956454891 : Int) * (29956454891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P01AtanDown ^ 2) = (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) := pow_two q11EdgeS000G031082P01AtanDown
  have hBridge10 : (q11EdgeS000G031082P01AtanDown ^ 2) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (648519940327883988941387903438222145135274169556841562983369910149585512941329741921 : Int) * (897389189636517821881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (581974783713962706786097868811462601694402293175786714115220614848125703578297747276432837140358776773401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P01AtanP4 * (q11EdgeS000G031082P01AtanDown ^ 2)) = N3.frac (581974783713962706786097868811462601694402293175786714115220614848125703578297747276432837140358776773401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (581974783713962706786097868811462601694402293175786714115220614848125703578297747276432837140358776773401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (581974783713962706786097868811462601694402293175786714115220614848125703578297747276432837140358776773401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P01AtanP4 * (q11EdgeS000G031082P01AtanDown ^ 2)) = q11EdgeS000G031082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P01AtanDown ^ 2) 4 q11EdgeS000G031082P01AtanP4 q11EdgeS000G031082P01AtanP5 q11EdgeS000G031082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_deb2f7b09f6fed32 : q11EdgeS000G031082P01AtanP6 = N3.frac (522257879545960723138298776818096891265537957189169881459256029631879147137101593885873752372439671357680729432475697616587281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanP6_exact : (q11EdgeS000G031082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G031082P01AtanP6 = N3.frac (522257879545960723138298776818096891265537957189169881459256029631879147137101593885873752372439671357680729432475697616587281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_deb2f7b09f6fed32
  have hBridge2 : q11EdgeS000G031082P01AtanP5 = N3.frac (581974783713962706786097868811462601694402293175786714115220614848125703578297747276432837140358776773401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a2a19619f543a06
  have hBridge3 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29956454891 : Int) * (29956454891 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (897389189636517821881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P01AtanDown ^ 2) = (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanDown) := pow_two q11EdgeS000G031082P01AtanDown
  have hBridge10 : (q11EdgeS000G031082P01AtanDown ^ 2) = N3.frac (897389189636517821881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (581974783713962706786097868811462601694402293175786714115220614848125703578297747276432837140358776773401 : Int) * (897389189636517821881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (522257879545960723138298776818096891265537957189169881459256029631879147137101593885873752372439671357680729432475697616587281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P01AtanP5 * (q11EdgeS000G031082P01AtanDown ^ 2)) = N3.frac (522257879545960723138298776818096891265537957189169881459256029631879147137101593885873752372439671357680729432475697616587281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (522257879545960723138298776818096891265537957189169881459256029631879147137101593885873752372439671357680729432475697616587281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (522257879545960723138298776818096891265537957189169881459256029631879147137101593885873752372439671357680729432475697616587281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P01AtanP5 * (q11EdgeS000G031082P01AtanDown ^ 2)) = q11EdgeS000G031082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P01AtanDown ^ 2) 5 q11EdgeS000G031082P01AtanP5 q11EdgeS000G031082P01AtanP6 q11EdgeS000G031082P01AtanP5_exact hBridge19
def q11EdgeS000G031082P01AtanSeries : QI := ⟨((382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959 : Rat) / (4095 * 2 ^ 520)), ((382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G031082P01AtanShifted : QI := ⟨((382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959 : Rat) / (4095 * 2 ^ 520)), ((382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G031082P01AtanPositive : QI := ⟨((413813484429288538243566584356671114561837046833624005864498969029339783607258399382573460622610574550764588121991159684408722655744352997418430182975247239153583581977406187 : Rat) / (78105926513671875 * 2 ^ 520)), ((413813484429532365307960175299768231499673099602862331059019477894122847507331905353580118054569633747430873109939818532883391624557871966614900545282988165428478803966661909 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS000G031082P01AtanValue : QI := ⟨((848579890121 : Rat) / 549755813888), ((424289945061 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_507c2a8c7e7be85f : q11EdgeS000G031082P01AtanSeries.lo = N3.frac (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f56c00924e6621b : q11EdgeS000G031082P01AtanSeries.hi = N3.frac (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanSeries_exact : atser q11EdgeS000G031082P01AtanRatio = q11EdgeS000G031082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082P01AtanRatio q11EdgeS000G031082P01AtanDown q11EdgeS000G031082P01AtanUp q11EdgeS000G031082P01AtanH0 q11EdgeS000G031082P01AtanP6 q11EdgeS000G031082P01AtanSeries
    q11EdgeS000G031082P01AtanDown_exact q11EdgeS000G031082P01AtanUp_exact q11EdgeS000G031082P01AtanH0_exact q11EdgeS000G031082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P01AtanDown = N3.frac (29956454891) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P01AtanUp = N3.frac (7489113723) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G031082P01AtanH0 = N3.frac (813207535963836285859058201792294598869630620025994740408310551744615106431726014600371537304145562871951349944023953964503) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e8167f2fa2146f44
  have hBridge7 : q11EdgeS000G031082P01AtanP6 = N3.frac (522257879545960723138298776818096891265537957189169881459256029631879147137101593885873752372439671357680729432475697616587281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_deb2f7b09f6fed32
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29956454891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29956454891 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (29956454891 : Int) * (813207535963836285859058201792294598869630620025994740408310551744615106431726014600371537304145562871951349944023953964503 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (24360814868121921904645858205734448502421029258641072688444809964856883787979164327647237349091960301471415023744708951961094734734173 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanH0) = N3.frac (24360814868121921904645858205734448502421029258641072688444809964856883787979164327647237349091960301471415023744708951961094734734173) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29956454891 : Int) * (522257879545960723138298776818096891265537957189169881459256029631879147137101593885873752372439671357680729432475697616587281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (15644994610087883963950187262231796035663419717385656707670020506087147006776135689726378465065893246645227497623934266105053096640841371 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanP6) = N3.frac (15644994610087883963950187262231796035663419717385656707670020506087147006776135689726378465065893246645227497623934266105053096640841371) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15644994610087883963950187262231796035663419717385656707670020506087147006776135689726378465065893246645227497623934266105053096640841371 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (15644994610087883963950187262231796035663419717385656707670020506087147006776135689726378465065893246645227497623934266105053096640841371 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanP6) / (13 : Rat)) = N3.frac (15644994610087883963950187262231796035663419717385656707670020506087147006776135689726378465065893246645227497623934266105053096640841371) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((24360814868121921904645858205734448502421029258641072688444809964856883787979164327647237349091960301471415023744708951961094734734173 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (15644994610087883963950187262231796035663419717385656707670020506087147006776135689726378465065893246645227497623934266105053096640841371 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanH0) - ((q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanP6) / (13 : Rat))) = N3.frac (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((24360814868121921904645858205734448502421029258641072688444809964856883787979164327647237349091960301471415023744708951961094734734173 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (15644994610087883963950187262231796035663419717385656707670020506087147006776135689726378465065893246645227497623934266105053096640841371 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (382855435052019006588820957468533875816388406857693050449633614758205928249721042349303416781570309566731871281963856149948446805666371266359417372905502613689 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanH0) + ((q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanP6) / (13 : Rat))) = N3.frac (382855435052019006588820957468533875816388406857693050449633614758205928249721042349303416781570309566731871281963856149948446805666371266359417372905502613689) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7489113723 : Int) * 1099511627776 - (29956454891 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G031082P01AtanUp - q11EdgeS000G031082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((382855435052019006588820957468533875816388406857693050449633614758205928249721042349303416781570309566731871281963856149948446805666371266359417372905502613689 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanH0) + ((q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P01AtanUp - q11EdgeS000G031082P01AtanDown)) = N3.frac (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082P01AtanSeries.lo = N3.frac (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_507c2a8c7e7be85f
  have hBridge52 : q11EdgeS000G031082P01AtanSeries.hi = N3.frac (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f56c00924e6621b
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanH0) - ((q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanP6) / (13 : Rat))) = q11EdgeS000G031082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanH0) + ((q11EdgeS000G031082P01AtanDown * q11EdgeS000G031082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P01AtanUp - q11EdgeS000G031082P01AtanDown)) = q11EdgeS000G031082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c9c08d483c92b6eb : q11EdgeS000G031082P01AtanShifted.lo = N3.frac (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_216f87ab94b6f7dd : q11EdgeS000G031082P01AtanShifted.hi = N3.frac (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanShifted_exact : atanS q11EdgeS000G031082P01AtanReduced = q11EdgeS000G031082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082P01AtanReduced q11EdgeS000G031082P01AtanRatio q11EdgeS000G031082P01AtanIndex q11EdgeS000G031082P01AtanSeries q11EdgeS000G031082P01AtanShifted
    q11EdgeS000G031082P01AtanIndex_exact q11EdgeS000G031082P01AtanRatio_exact q11EdgeS000G031082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P01AtanSeries.lo = N3.frac (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_507c2a8c7e7be85f
  have hBridge5 : q11EdgeS000G031082P01AtanSeries.hi = N3.frac (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f56c00924e6621b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082P01AtanSeries.lo) = N3.frac (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082P01AtanSeries.hi) = N3.frac (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082P01AtanShifted.lo = N3.frac (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9c08d483c92b6eb
  have hBridge17 : q11EdgeS000G031082P01AtanShifted.hi = N3.frac (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_216f87ab94b6f7dd
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082P01AtanSeries.lo) = q11EdgeS000G031082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082P01AtanSeries.hi) = q11EdgeS000G031082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9c61c2084c9cb0ca : q11EdgeS000G031082P01AtanPositive.lo = N3.frac (413813484429288538243566584356671114561837046833624005864498969029339783607258399382573460622610574550764588121991159684408722655744352997418430182975247239153583581977406187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3bb11b075af67cdf : q11EdgeS000G031082P01AtanPositive.hi = N3.frac (413813484429532365307960175299768231499673099602862331059019477894122847507331905353580118054569633747430873109939818532883391624557871966614900545282988165428478803966661909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P01AtanPositive_exact : atanP q11EdgeS000G031082P01AtanMagnitude = q11EdgeS000G031082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082P01AtanMagnitude q11EdgeS000G031082P01AtanReduced q11EdgeS000G031082P01AtanShifted q11EdgeS000G031082P01AtanPositive
    q11EdgeS000G031082P01AtanReduced_exact q11EdgeS000G031082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P01AtanMagnitude = N3.frac (5077733283702747896087) (138344046775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (138344046775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138344046774999999999 rfl
  have hInt7 : (1 : Int) * 138344046775000000000 < (5077733283702747896087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4939389236927747896086 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082P01AtanShifted.lo = N3.frac (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9c08d483c92b6eb
  have hBridge24 : q11EdgeS000G031082P01AtanShifted.hi = N3.frac (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_216f87ab94b6f7dd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (382855435064802566902364945656041516472391422879733559843846671620974175999386939619770356995962963058776870903863347432890606926423230726766102901234760884409 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (413813484429288538243566584356671114561837046833624005864498969029339783607258399382573460622610574550764588121991159684408722655744352997418430182975247239153583581977406187 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P01AtanShifted.hi) = N3.frac (413813484429288538243566584356671114561837046833624005864498969029339783607258399382573460622610574550764588121991159684408722655744352997418430182975247239153583581977406187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (382855435052019006578964610864178508919099788882487018947165660336252964523888929430468514167301344082204252848972343404561953482163292678713233922021772549959 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (413813484429532365307960175299768231499673099602862331059019477894122847507331905353580118054569633747430873109939818532883391624557871966614900545282988165428478803966661909 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P01AtanShifted.lo) = N3.frac (413813484429532365307960175299768231499673099602862331059019477894122847507331905353580118054569633747430873109939818532883391624557871966614900545282988165428478803966661909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082P01AtanPositive.lo = N3.frac (413813484429288538243566584356671114561837046833624005864498969029339783607258399382573460622610574550764588121991159684408722655744352997418430182975247239153583581977406187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c61c2084c9cb0ca
  have hBridge46 : q11EdgeS000G031082P01AtanPositive.hi = N3.frac (413813484429532365307960175299768231499673099602862331059019477894122847507331905353580118054569633747430873109939818532883391624557871966614900545282988165428478803966661909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bb11b075af67cdf
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (413813484429288538243566584356671114561837046833624005864498969029339783607258399382573460622610574550764588121991159684408722655744352997418430182975247239153583581977406187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (413813484429288538243566584356671114561837046833624005864498969029339783607258399382573460622610574550764588121991159684408722655744352997418430182975247239153583581977406187 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P01AtanShifted.hi) = q11EdgeS000G031082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (413813484429532365307960175299768231499673099602862331059019477894122847507331905353580118054569633747430873109939818532883391624557871966614900545282988165428478803966661909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (413813484429532365307960175299768231499673099602862331059019477894122847507331905353580118054569633747430873109939818532883391624557871966614900545282988165428478803966661909 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P01AtanShifted.lo) = q11EdgeS000G031082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082P01AtanValue_exact : atanI q11EdgeS000G031082P01AtanArgument = q11EdgeS000G031082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082P01AtanArgument q11EdgeS000G031082P01AtanMagnitude q11EdgeS000G031082P01AtanPositive q11EdgeS000G031082P01AtanValue
    q11EdgeS000G031082P01AtanMagnitude_exact q11EdgeS000G031082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P01AtanArgument = N3.frac (5077733283702747896087) (138344046775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (138344046775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138344046774999999999 rfl
  have hInt7 : (0 : Int) * 138344046775000000000 ≤ (5077733283702747896087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077733283702747896087 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P01AtanPositive.lo = N3.frac (413813484429288538243566584356671114561837046833624005864498969029339783607258399382573460622610574550764588121991159684408722655744352997418430182975247239153583581977406187) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c61c2084c9cb0ca
  have hBridge10 : q11EdgeS000G031082P01AtanPositive.hi = N3.frac (413813484429532365307960175299768231499673099602862331059019477894122847507331905353580118054569633747430873109939818532883391624557871966614900545282988165428478803966661909) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bb11b075af67cdf
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1697159780242 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (413813484429288538243566584356671114561837046833624005864498969029339783607258399382573460622610574550764588121991159684408722655744352997418430182975247239153583581977406187 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33875408528970769625097512349413338017182975018071382495108138444978201596354336808078410340635170266970830855266712118370987654056723835130988994660199883646613522703450112 rfl
  have hInt13 : (413813484429288538243566584356671114561837046833624005864498969029339783607258399382573460622610574550764588121991159684408722655744352997418430182975247239153583581977406187 : Int) * 1099511627776 < ((1697159780242 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 234215282257723249528982723820767032549360008552855623763573424602095156329188509236861410220856380203686788574780457697283905657051289855936617414909694516353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS000G031082P01AtanPositive.lo) = N3.frac (1697159780242) 1099511627776 := root129_rdn_cert (1697159780242 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1697159780244 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (413813484429532365307960175299768231499673099602862331059019477894122847507331905353580118054569633747430873109939818532883391624557871966614900545282988165428478803966661909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33875410209517498657619311351971950774503425758420913969891045284348399903596865109251731695233539554455645027708554905623715558813440958788084278894359056898041201645584383 rfl
  have hInt17 : (413813484429532365307960175299768231499673099602862331059019477894122847507331905353580118054569633747430873109939818532883391624557871966614900545282988165428478803966661909 : Int) * 1099511627776 ≤ (1697159780244 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 234215280577176520496460924818208419792039557812506092288790517762724958021945980935688088866258010916201974402338614910031177752294572732279522130675535343101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS000G031082P01AtanPositive.hi) = N3.frac (1697159780244) 1099511627776 := root129_rup_cert (1697159780244 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082P01AtanValue.lo = N3.frac (848579890121) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G031082P01AtanValue.hi = N3.frac (424289945061) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697159780242 : Int) * 549755813888 = (848579890121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082P01AtanPositive.lo) = q11EdgeS000G031082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697159780244 : Int) * 274877906944 = (424289945061 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082P01AtanPositive.hi) = q11EdgeS000G031082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082P01 : EV := ⟨⟨((-557048229767 : Rat) / 1099511627776), ((-139262057441 : Rat) / 274877906944)⟩, ⟨((389425835373 : Rat) / 549755813888), ((778851670747 : Rat) / 1099511627776)⟩, ⟨((848579890121 : Rat) / 549755813888), ((424289945061 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G031082P01AtU_exact : edge q11EdgeS000G031082P01U q11EdgeS000G031082Y = q11EdgeS000G031082P01 := by
  refine q11Edge082_exact q11EdgeS000G031082P01U q11EdgeS000G031082Y q11EdgeS000G031082P01LogArgument q11EdgeS000G031082P01AtanArgument q11EdgeS000G031082P01LogValue q11EdgeS000G031082P01AtanValue q11EdgeS000G031082P01
    q11EdgeS000G031082P01LogArgument_exact q11EdgeS000G031082P01AtanArgument_exact q11EdgeS000G031082P01LogValue_exact q11EdgeS000G031082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P01U = N3.frac (5077733283702747896087) (2501459855859200502500) := rfl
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
  have hInt17 : 0 < (2501459855859200502500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2501459855859200502499 rfl
  have hInt18 : (0 : Int) * 2501459855859200502500 ≤ (5077733283702747896087 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5077733283702747896087 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082P01LogValue.lo = N3.frac (389425835373) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G031082P01LogValue.hi = N3.frac (778851670747) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (389425835373 : Int) * (549755813888 : Int) = (389425835373 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.lo) = N3.frac (389425835373) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (778851670747 : Int) * (1099511627776 : Int) = (778851670747 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.hi) = N3.frac (778851670747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082P01AtanValue.lo = N3.frac (848579890121) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G031082P01AtanValue.hi = N3.frac (424289945061) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((389425835373 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-160329978515 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.lo) - (1 : Rat)) = N3.frac (-160329978515) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (275038419793206787556973215744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5077733283702747896087 : Int) * (-160329978515 : Int) * (275038419793206787556973215744000 : Int) = (-162822573656192393965218032514161 : Int) * 2501459855859200502500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.lo) - (1 : Rat))) = N3.frac (-162822573656192393965218032514161) (275038419793206787556973215744000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297475309268856055577706496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (848579890121 : Int) * (4297475309268856055577706496 : Int) = (366862425035074951280546875 : Int) * 1000583942343680201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082P01AtanValue.lo) = N3.frac (366862425035074951280546875) (4297475309268856055577706496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (275038419793206787556973215744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297475309268856055577706496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (275038419793206787556973215744000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-162822573656192393965218032514161 : Int) * 4297475309268856055577706496 + (366862425035074951280546875 : Int) * 275038419793206787556973215744000) * (275038419793206787556973215744000 : Int) = (-139343378453947597083263032514161 : Int) * 275038419793206787556973215744000 * 4297475309268856055577706496 := rfl
  have hBridge57 : ((q11EdgeS000G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P01AtanValue.lo)) = N3.frac (-139343378453947597083263032514161) (275038419793206787556973215744000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((778851670747 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320659957029 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320659957029) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2501459855859200502500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2750384197932067875569732157440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5077733283702747896087 : Int) * (-320659957029 : Int) * (2750384197932067875569732157440000 : Int) = (-1628225736556846206368477577245523 : Int) * 2501459855859200502500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1628225736556846206368477577245523) (2750384197932067875569732157440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148737654634428027788853248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (424289945061 : Int) * (2148737654634428027788853248 : Int) = (183431212517753638213359375 : Int) * 1000583942343680201 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082P01AtanValue.hi) = N3.frac (183431212517753638213359375) (2148737654634428027788853248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2750384197932067875569732157440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148737654634428027788853248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2750384197932067875569732157440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1628225736556846206368477577245523 : Int) * 2148737654634428027788853248 + (183431212517753638213359375 : Int) * 2750384197932067875569732157440000) * (2750384197932067875569732157440000 : Int) = (-1393433784534121549455377577245523 : Int) * 2750384197932067875569732157440000 * 2148737654634428027788853248 := rfl
  have hBridge77 : ((q11EdgeS000G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P01AtanValue.hi)) = N3.frac (-1393433784534121549455377577245523) (2750384197932067875569732157440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (275038419793206787556973215744000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-557048229767 : Int) * 275038419793206787556973215744000 ≤ (-139343378453947597083263032514161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11726498758445801617398970712064 rfl
  have hInt80 : (-139343378453947597083263032514161 : Int) * 1099511627776 < ((-557048229767 : Int)+1) * 275038419793206787556973215744000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 263311921034760985939574245031935 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P01AtanValue.lo))) = N3.frac (-557048229767) 1099511627776 := root129_rdn_cert (-557048229767 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2750384197932067875569732157440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-557048229764 : Int)-1) * 2750384197932067875569732157440000 < (-1393433784534121549455377577245523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503745156022102883230102063153151 rfl
  have hInt84 : (-1393433784534121549455377577245523 : Int) * 1099511627776 ≤ (-557048229764 : Int) * 2750384197932067875569732157440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2246639041909964992339630094286848 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P01AtanValue.hi))) = N3.frac (-557048229764) 1099511627776 := root129_rup_cert (-557048229764 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082P01.g.lo = N3.frac (-557048229767) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-557048229767 : Int) * 1099511627776 = (-557048229767 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P01AtanValue.lo))) = q11EdgeS000G031082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082P01.g.hi = N3.frac (-139262057441) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-557048229764 : Int) * 274877906944 = (-139262057441 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P01AtanValue.hi))) = q11EdgeS000G031082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082P01.l.lo = N3.frac (389425835373) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (389425835373 : Int) * 549755813888 = (389425835373 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.lo) = q11EdgeS000G031082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082P01.l.hi = N3.frac (778851670747) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (778851670747 : Int) * 1099511627776 = (778851670747 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P01LogValue.hi) = q11EdgeS000G031082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082P01.a.lo = N3.frac (848579890121) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848579890121 : Int) * 549755813888 = (848579890121 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G031082P01AtanValue.lo = q11EdgeS000G031082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082P01.a.hi = N3.frac (424289945061) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (424289945061 : Int) * 274877906944 = (424289945061 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G031082P01AtanValue.hi = q11EdgeS000G031082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082P01_exact : edge (q11EdgeS000G031082X - pinnedEdge 1) q11EdgeS000G031082Y = q11EdgeS000G031082P01 := by
  rw [q11EdgeS000G031082P01U_exact]
  exact q11EdgeS000G031082P01AtU_exact

end Li2Lean.P0.Q11Data
end
