/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G012.Coordinates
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
def q11EdgeS001G012082P06U : Rat := ((7022665061743158362721 : Rat) / 5008115926149227645000)
def q11EdgeS001G012082P06LogArgument : Rat := ((49530628211023861724616247534044157402523841 : Rat) / 25081225129749536167070217430032246025000000)
def q11EdgeS001G012082P06AtanArgument : Rat := ((2340888353914386120907 : Rat) / 153768816950000000000)
theorem q11EdgeS001G012082P06U_exact : q11EdgeS001G012082X - pinnedEdge 6 = q11EdgeS001G012082P06U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 32 - (32 : Int) * 5008115926149227645000) * (5008115926149227645000 : Int) = (7022665061743158362721 : Int) * 5008115926149227645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G012082X - pinnedEdge 6) = N3.frac (7022665061743158362721) (5008115926149227645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082P06U = N3.frac (7022665061743158362721) (5008115926149227645000) := rfl
  have hInt9 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7022665061743158362721 : Int) * 5008115926149227645000 = (7022665061743158362721 : Int) * 5008115926149227645000 := rfl
  have hBridge12 : (q11EdgeS001G012082X - pinnedEdge 6) = q11EdgeS001G012082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082P06LogArgument_exact : q11EdgeS001G012082P06U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082P06LogArgument := by
  have hBridge1 : q11EdgeS001G012082P06U = N3.frac (7022665061743158362721) (5008115926149227645000) := rfl
  have hInt2 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7022665061743158362721 : Int) * (7022665061743158362721 : Int) * (25081225129749536167070217430032246025000000 : Int) = (49317824569428038258893747534044157402523841 : Int) * 5008115926149227645000 * 5008115926149227645000 := rfl
  have hBridge6 : (q11EdgeS001G012082P06U * q11EdgeS001G012082P06U) = N3.frac (49317824569428038258893747534044157402523841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06U ^ 2) = (q11EdgeS001G012082P06U * q11EdgeS001G012082P06U) := pow_two q11EdgeS001G012082P06U
  have hBridge8 : (q11EdgeS001G012082P06U ^ 2) = N3.frac (49317824569428038258893747534044157402523841) (25081225129749536167070217430032246025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt10 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92261290170000000 : Int) * (92261290170000000 : Int) * (1003249005189981446682808697201289841 : Int) = (8512145663832938628900000000000000 : Int) * 1001623185229845529 * 1001623185229845529 := rfl
  have hBridge14 : (q11EdgeS001G012082Y * q11EdgeS001G012082Y) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G012082Y ^ 2) = (q11EdgeS001G012082Y * q11EdgeS001G012082Y) := pow_two q11EdgeS001G012082Y
  have hBridge16 : (q11EdgeS001G012082Y ^ 2) = N3.frac (8512145663832938628900000000000000) (1003249005189981446682808697201289841) := hBridge15.trans hBridge14
  have hInt17 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1003249005189981446682808697201289841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49317824569428038258893747534044157402523841 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 25081225129749536167070217430032246025000000) * (25081225129749536167070217430032246025000000 : Int) = (49530628211023861724616247534044157402523841 : Int) * 25081225129749536167070217430032246025000000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082P06U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (49530628211023861724616247534044157402523841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082P06LogArgument = N3.frac (49530628211023861724616247534044157402523841) (25081225129749536167070217430032246025000000) := rfl
  have hInt23 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49530628211023861724616247534044157402523841 : Int) * 25081225129749536167070217430032246025000000 = (49530628211023861724616247534044157402523841 : Int) * 25081225129749536167070217430032246025000000 := rfl
  have hBridge26 : ((q11EdgeS001G012082P06U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082P06AtanArgument_exact : q11EdgeS001G012082P06U / q11EdgeS001G012082Y = q11EdgeS001G012082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G012082P06U = N3.frac (7022665061743158362721) (5008115926149227645000) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7022665061743158362721 : Int) * 1001623185229845529 * (153768816950000000000 : Int) = (2340888353914386120907 : Int) * 5008115926149227645000 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082P06U / q11EdgeS001G012082Y) = N3.frac (2340888353914386120907) (153768816950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082P06AtanArgument = N3.frac (2340888353914386120907) (153768816950000000000) := rfl
  have hInt10 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2340888353914386120907 : Int) * 153768816950000000000 = (2340888353914386120907 : Int) * 153768816950000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082P06U / q11EdgeS001G012082Y) = q11EdgeS001G012082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082P06LogK : Int := 1
def q11EdgeS001G012082P06LogDown : Rat := ((271415677301 : Rat) / 274877906944)
def q11EdgeS001G012082P06LogUp : Rat := ((1085662709205 : Rat) / 1099511627776)
def q11EdgeS001G012082P06LogY : Rat := ((-3462229643 : Rat) / 546293584245)
theorem q11EdgeS001G012082P06LogK_exact : logRed q11EdgeS001G012082P06LogArgument = q11EdgeS001G012082P06LogK := by
  have hBridge1 : q11EdgeS001G012082P06LogArgument = N3.frac (49530628211023861724616247534044157402523841) (25081225129749536167070217430032246025000000) := rfl
  have hInt2 : (25081225129749536167070217430032246025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8926266760628893557104884148173666054677761 : Int) * 49530628211023861724616247534044157402523841 + (-17627671612768030268795326892480301138807815 : Int) * 25081225129749536167070217430032246025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082P06LogArgument.num = (49530628211023861724616247534044157402523841 : Int) ∧ q11EdgeS001G012082P06LogArgument.den = (25081225129749536167070217430032246025000000 : Nat) := N3.canonical hInt2 (8926266760628893557104884148173666054677761) (-17627671612768030268795326892480301138807815) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49530628211023861724616247534044157402523841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49530628211023861724616247534044157402523841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49530628211023861724616247534044157402523841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25081225129749536167070217430032246025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25081225129749536167070217430032246025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25081225129749536167070217430032246025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50162450259499072334140434860064492050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49530628211023861724616247534044157402523841 : Int) * 1 * (50162450259499072334140434860064492050000000 : Int) = (49530628211023861724616247534044157402523841 : Int) * 25081225129749536167070217430032246025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082P06LogArgument / pow2z (1 : Int)) = N3.frac (49530628211023861724616247534044157402523841) (50162450259499072334140434860064492050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50162450259499072334140434860064492050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50162450259499072334140434860064492049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49530628211023861724616247534044157402523841 : Int) * 3 ≤ (4 : Int) * 50162450259499072334140434860064492050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52057916404924704162712996838125495992428477 rfl
  have hBridge42 : (q11EdgeS001G012082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50162450259499072334140434860064492050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50162450259499072334140434860064492049999999 rfl
  have hInt45 : (2 : Int) * 50162450259499072334140434860064492050000000 ≤ (49530628211023861724616247534044157402523841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48266984114073440505567872882003488107571523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G012082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G012082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49530628211023861724616247534044157402523841 : Int) - (Nat.log2 25081225129749536167070217430032246025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G012082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G012082P06LogDown_exact : rdn (q11EdgeS001G012082P06LogArgument / pow2z q11EdgeS001G012082P06LogK) = q11EdgeS001G012082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G012082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P06LogArgument = N3.frac (49530628211023861724616247534044157402523841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50162450259499072334140434860064492050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49530628211023861724616247534044157402523841 : Int) * 1 * (50162450259499072334140434860064492050000000 : Int) = (49530628211023861724616247534044157402523841 : Int) * 25081225129749536167070217430032246025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P06LogArgument / pow2z q11EdgeS001G012082P06LogK) = N3.frac (49530628211023861724616247534044157402523841) (50162450259499072334140434860064492050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50162450259499072334140434860064492050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085662709204 : Int) * 50162450259499072334140434860064492050000000 ≤ (49530628211023861724616247534044157402523841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32057326202684522313536416746228640357807616 rfl
  have hInt18 : (49530628211023861724616247534044157402523841 : Int) * 1099511627776 < ((1085662709204 : Int)+1) * 50162450259499072334140434860064492050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18105124056814550020604018113835851692192383 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082P06LogArgument / pow2z q11EdgeS001G012082P06LogK)) = N3.frac (1085662709204) 1099511627776 := root129_rdn_cert (1085662709204 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P06LogDown = N3.frac (271415677301) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085662709204 : Int) * 274877906944 = (271415677301 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082P06LogArgument / pow2z q11EdgeS001G012082P06LogK)) = q11EdgeS001G012082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P06LogUp_exact : rup (q11EdgeS001G012082P06LogArgument / pow2z q11EdgeS001G012082P06LogK) = q11EdgeS001G012082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G012082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P06LogArgument = N3.frac (49530628211023861724616247534044157402523841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50162450259499072334140434860064492050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49530628211023861724616247534044157402523841 : Int) * 1 * (50162450259499072334140434860064492050000000 : Int) = (49530628211023861724616247534044157402523841 : Int) * 25081225129749536167070217430032246025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P06LogArgument / pow2z q11EdgeS001G012082P06LogK) = N3.frac (49530628211023861724616247534044157402523841) (50162450259499072334140434860064492050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50162450259499072334140434860064492050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085662709205 : Int)-1) * 50162450259499072334140434860064492050000000 < (49530628211023861724616247534044157402523841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32057326202684522313536416746228640357807615 rfl
  have hInt18 : (49530628211023861724616247534044157402523841 : Int) * 1099511627776 ≤ (1085662709205 : Int) * 50162450259499072334140434860064492050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18105124056814550020604018113835851692192384 rfl
  have hBridge19 : (rup (q11EdgeS001G012082P06LogArgument / pow2z q11EdgeS001G012082P06LogK)) = N3.frac (1085662709205) 1099511627776 := root129_rup_cert (1085662709205 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P06LogUp = N3.frac (1085662709205) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085662709205 : Int) * 1099511627776 = (1085662709205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082P06LogArgument / pow2z q11EdgeS001G012082P06LogK)) = q11EdgeS001G012082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P06LogY_exact : logCoordinate q11EdgeS001G012082P06LogDown = q11EdgeS001G012082P06LogY := by
  have hBridge1 : q11EdgeS001G012082P06LogDown = N3.frac (271415677301) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((271415677301 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-3462229643 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082P06LogDown - (1 : Rat)) = N3.frac (-3462229643) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((271415677301 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (546293584245 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082P06LogDown + (1 : Rat)) = N3.frac (546293584245) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3462229643 : Int) * 274877906944 * (546293584245 : Int) = (-3462229643 : Int) * 274877906944 * (546293584245 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082P06LogDown - (1 : Rat)) / (q11EdgeS001G012082P06LogDown + (1 : Rat))) = N3.frac (-3462229643) (546293584245) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082P06LogDown = ((q11EdgeS001G012082P06LogDown - (1 : Rat)) / (q11EdgeS001G012082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082P06LogDown = N3.frac (-3462229643) (546293584245) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt23 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3462229643 : Int) * 546293584245 = (-3462229643 : Int) * 546293584245 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082P06LogDown = q11EdgeS001G012082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082P06LogH0 : Rat := ((60762591270708372477243243630816067726592875136099009919589668897918788314252786203769242432190953191697250339056462356 : Rat) / 60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375)
def q11EdgeS001G012082P06LogH1 : Rat := ((67868380066166488400689271531685666608924235488949131144077470213603330335045881259057703836069 : Rat) / 203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375)
def q11EdgeS001G012082P06LogH2 : Rat := ((136448424986521456973487441746322684877090817292014273869553832438724256 : Rat) / 682222551313009061515789414820148182360202650553651900088676403921234375)
def q11EdgeS001G012082P06LogH3 : Rat := ((326579860097438884927076099583127229250905306669 : Rat) / 2285987603417114710656454094813954112866282349375)
def q11EdgeS001G012082P06LogH4 : Rat := ((121589309828394290577308 : Rat) / 1094267827353246011473425)
def q11EdgeS001G012082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P06LogP1 : Rat := ((11987034100867907449 : Rat) / 298436680187248912220025)
def q11EdgeS001G012082P06LogP2 : Rat := ((143688986535370082374367285140029687601 : Rat) / 89064452081186287428173536161582627774011000625)
def q11EdgeS001G012082P06LogP3 : Rat := ((1722404781518630775294658009362416113720472968050050839849 : Rat) / 26580099401805547851264522655330448663384518852739684419039340412515625)
def q11EdgeS001G012082P06LogP4 : Rat := ((20646524851561764828839740288224280069789940021879799516777379979633653135201 : Rat) / 7932476624521928406000743984637088759395367479738727682246002429363511214865312838513750390625)
def q11EdgeS001G012082P06LogP5 : Rat := ((247490597460087585974116705248624494267897650534460831719026676907763594198253813201223152012249 : Rat) / 2367341989485278519837060895781034654063425558297180949620816440785540029641021622691454411528900039978094179697265625)
def q11EdgeS001G012082P06LogP6 : Rat := ((2966678231398242215151489159254274600565162267845431387398791781950723486310994928633769752150308490233590246342801 : Rat) / 706501684209863642719394858787676465463530685847252100508528631425415087982293018150817813387253784772003745655476228481150649544140869140625)
theorem q11EdgeS001G012082P06LogH6_exact : hsum (q11EdgeS001G012082P06LogY ^ 2) 6 0 = q11EdgeS001G012082P06LogH6 := by
  have hBridge1 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt2 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge6 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge8 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082P06LogH5_exact : hsum (q11EdgeS001G012082P06LogY ^ 2) 5 1 = q11EdgeS001G012082P06LogH5 := by
  have hBridge1 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt2 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge6 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge8 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11987034100867907449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 298436680187248912220025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH6)) = q11EdgeS001G012082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P06LogY ^ 2) 5 0 q11EdgeS001G012082P06LogH6 q11EdgeS001G012082P06LogH5 q11EdgeS001G012082P06LogH6_exact hBridge32
theorem q11EdgeS001G012082P06LogH4_exact : hsum (q11EdgeS001G012082P06LogY ^ 2) 4 2 = q11EdgeS001G012082P06LogH4 := by
  have hBridge1 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt2 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge6 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge8 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P06LogH4 = N3.frac (121589309828394290577308) (1094267827353246011473425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3282803482059738034420275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11987034100867907449 : Int) * (1 : Int) * (3282803482059738034420275 : Int) = (11987034100867907449 : Int) * 298436680187248912220025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH5) = N3.frac (11987034100867907449) (3282803482059738034420275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3282803482059738034420275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1094267827353246011473425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3282803482059738034420275 + (11987034100867907449 : Int) * 9) * (1094267827353246011473425 : Int) = (121589309828394290577308 : Int) * 9 * 3282803482059738034420275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH5)) = N3.frac (121589309828394290577308) (1094267827353246011473425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1094267827353246011473425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1094267827353246011473425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (121589309828394290577308 : Int) * 1094267827353246011473425 = (121589309828394290577308 : Int) * 1094267827353246011473425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH5)) = q11EdgeS001G012082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P06LogY ^ 2) 4 1 q11EdgeS001G012082P06LogH5 q11EdgeS001G012082P06LogH4 q11EdgeS001G012082P06LogH5_exact hBridge32
theorem q11EdgeS001G012082P06LogH3_exact : hsum (q11EdgeS001G012082P06LogY ^ 2) 3 3 = q11EdgeS001G012082P06LogH3 := by
  have hBridge1 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt2 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge6 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge8 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P06LogH3 = N3.frac (326579860097438884927076099583127229250905306669) (2285987603417114710656454094813954112866282349375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P06LogH4 = N3.frac (121589309828394290577308) (1094267827353246011473425) := rfl
  have hInt19 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1094267827353246011473425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326569657631016387236636299259136301838040335625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11987034100867907449 : Int) * (121589309828394290577308 : Int) * (326569657631016387236636299259136301838040335625 : Int) = (1457495203213955777114331998703916123567292 : Int) * 298436680187248912220025 * 1094267827353246011473425 := rfl
  have hBridge23 : ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH4) = N3.frac (1457495203213955777114331998703916123567292) (326569657631016387236636299259136301838040335625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326569657631016387236636299259136301838040335625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2285987603417114710656454094813954112866282349375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326569657631016387236636299259136301838040335625 + (1457495203213955777114331998703916123567292 : Int) * 7) * (2285987603417114710656454094813954112866282349375 : Int) = (326579860097438884927076099583127229250905306669 : Int) * 7 * 326569657631016387236636299259136301838040335625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH4)) = N3.frac (326579860097438884927076099583127229250905306669) (2285987603417114710656454094813954112866282349375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2285987603417114710656454094813954112866282349375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2285987603417114710656454094813954112866282349375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (326579860097438884927076099583127229250905306669 : Int) * 2285987603417114710656454094813954112866282349375 = (326579860097438884927076099583127229250905306669 : Int) * 2285987603417114710656454094813954112866282349375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH4)) = q11EdgeS001G012082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P06LogY ^ 2) 3 2 q11EdgeS001G012082P06LogH4 q11EdgeS001G012082P06LogH3 q11EdgeS001G012082P06LogH4_exact hBridge32
theorem q11EdgeS001G012082P06LogH2_exact : hsum (q11EdgeS001G012082P06LogY ^ 2) 2 4 = q11EdgeS001G012082P06LogH2 := by
  have hBridge1 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt2 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge6 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge8 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P06LogH2 = N3.frac (136448424986521456973487441746322684877090817292014273869553832438724256) (682222551313009061515789414820148182360202650553651900088676403921234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P06LogH3 = N3.frac (326579860097438884927076099583127229250905306669) (2285987603417114710656454094813954112866282349375) := rfl
  have hInt19 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2285987603417114710656454094813954112866282349375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (682222551313009061515789414820148182360202650553651900088676403921234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11987034100867907449 : Int) * (326579860097438884927076099583127229250905306669 : Int) * (682222551313009061515789414820148182360202650553651900088676403921234375 : Int) = (3914723919644670329558782293048405050287181283893851818551654477381 : Int) * 298436680187248912220025 * 2285987603417114710656454094813954112866282349375 := rfl
  have hBridge23 : ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH3) = N3.frac (3914723919644670329558782293048405050287181283893851818551654477381) (682222551313009061515789414820148182360202650553651900088676403921234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (682222551313009061515789414820148182360202650553651900088676403921234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (682222551313009061515789414820148182360202650553651900088676403921234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 682222551313009061515789414820148182360202650553651900088676403921234375 + (3914723919644670329558782293048405050287181283893851818551654477381 : Int) * 5) * (682222551313009061515789414820148182360202650553651900088676403921234375 : Int) = (136448424986521456973487441746322684877090817292014273869553832438724256 : Int) * 5 * 682222551313009061515789414820148182360202650553651900088676403921234375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH3)) = N3.frac (136448424986521456973487441746322684877090817292014273869553832438724256) (682222551313009061515789414820148182360202650553651900088676403921234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (682222551313009061515789414820148182360202650553651900088676403921234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (682222551313009061515789414820148182360202650553651900088676403921234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136448424986521456973487441746322684877090817292014273869553832438724256 : Int) * 682222551313009061515789414820148182360202650553651900088676403921234375 = (136448424986521456973487441746322684877090817292014273869553832438724256 : Int) * 682222551313009061515789414820148182360202650553651900088676403921234375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH3)) = q11EdgeS001G012082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P06LogY ^ 2) 2 3 q11EdgeS001G012082P06LogH3 q11EdgeS001G012082P06LogH2 q11EdgeS001G012082P06LogH3_exact hBridge32
theorem q11EdgeS001G012082P06LogH1_exact : hsum (q11EdgeS001G012082P06LogY ^ 2) 1 5 = q11EdgeS001G012082P06LogH1 := by
  have hBridge1 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt2 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge6 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge8 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P06LogH1 = N3.frac (67868380066166488400689271531685666608924235488949131144077470213603330335045881259057703836069) (203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P06LogH2 = N3.frac (136448424986521456973487441746322684877090817292014273869553832438724256) (682222551313009061515789414820148182360202650553651900088676403921234375) := rfl
  have hInt19 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (682222551313009061515789414820148182360202650553651900088676403921234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11987034100867907449 : Int) * (136448424986521456973487441746322684877090817292014273869553832438724256 : Int) * (203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375 : Int) = (1635611923323149349572996457240556319424828962238751528338317937734385642649196217839382944 : Int) * 298436680187248912220025 * 682222551313009061515789414820148182360202650553651900088676403921234375 := rfl
  have hBridge23 : ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH2) = N3.frac (1635611923323149349572996457240556319424828962238751528338317937734385642649196217839382944) (203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375 + (1635611923323149349572996457240556319424828962238751528338317937734385642649196217839382944 : Int) * 3) * (203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375 : Int) = (67868380066166488400689271531685666608924235488949131144077470213603330335045881259057703836069 : Int) * 3 * 203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH2)) = N3.frac (67868380066166488400689271531685666608924235488949131144077470213603330335045881259057703836069) (203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67868380066166488400689271531685666608924235488949131144077470213603330335045881259057703836069 : Int) * 203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375 = (67868380066166488400689271531685666608924235488949131144077470213603330335045881259057703836069 : Int) * 203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH2)) = q11EdgeS001G012082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P06LogY ^ 2) 1 4 q11EdgeS001G012082P06LogH2 q11EdgeS001G012082P06LogH1 q11EdgeS001G012082P06LogH2_exact hBridge32
theorem q11EdgeS001G012082P06LogH0_exact : hsum (q11EdgeS001G012082P06LogY ^ 2) 0 6 = q11EdgeS001G012082P06LogH0 := by
  have hBridge1 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt2 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge6 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge8 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P06LogH0 = N3.frac (60762591270708372477243243630816067726592875136099009919589668897918788314252786203769242432190953191697250339056462356) (60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P06LogH1 = N3.frac (67868380066166488400689271531685666608924235488949131144077470213603330335045881259057703836069) (203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375) := rfl
  have hInt19 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11987034100867907449 : Int) * (67868380066166488400689271531685666608924235488949131144077470213603330335045881259057703836069 : Int) * (60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375 : Int) = (813540586223801425347305769511605631619139804698879322046917756594220133231221355245869615852165592833060159977981 : Int) * 298436680187248912220025 * 203600233362729495754019095605685278157814431979960677177647395686996787848209696188519593359375 := rfl
  have hBridge23 : ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH1) = N3.frac (813540586223801425347305769511605631619139804698879322046917756594220133231221355245869615852165592833060159977981) (60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375 + (813540586223801425347305769511605631619139804698879322046917756594220133231221355245869615852165592833060159977981 : Int) * 1) * (60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375 : Int) = (60762591270708372477243243630816067726592875136099009919589668897918788314252786203769242432190953191697250339056462356 : Int) * 1 * 60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH1)) = N3.frac (60762591270708372477243243630816067726592875136099009919589668897918788314252786203769242432190953191697250339056462356) (60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60762591270708372477243243630816067726592875136099009919589668897918788314252786203769242432190953191697250339056462356 : Int) * 60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375 = (60762591270708372477243243630816067726592875136099009919589668897918788314252786203769242432190953191697250339056462356 : Int) * 60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P06LogY ^ 2) * q11EdgeS001G012082P06LogH1)) = q11EdgeS001G012082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P06LogY ^ 2) 0 5 q11EdgeS001G012082P06LogH1 q11EdgeS001G012082P06LogH0 q11EdgeS001G012082P06LogH1_exact hBridge32
theorem q11EdgeS001G012082P06LogP0_exact : (q11EdgeS001G012082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P06LogP0 := by
  have hBridge1 : q11EdgeS001G012082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082P06LogP1_exact : (q11EdgeS001G012082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P06LogP1 := by
  have hBridge1 : q11EdgeS001G012082P06LogP1 = N3.frac (11987034100867907449) (298436680187248912220025) := rfl
  have hBridge2 : q11EdgeS001G012082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt4 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge8 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge10 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11987034100867907449 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 1 * 298436680187248912220025 := rfl
  have hBridge15 : (q11EdgeS001G012082P06LogP0 * (q11EdgeS001G012082P06LogY ^ 2)) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11987034100867907449 : Int) * 298436680187248912220025 = (11987034100867907449 : Int) * 298436680187248912220025 := rfl
  have hBridge19 : (q11EdgeS001G012082P06LogP0 * (q11EdgeS001G012082P06LogY ^ 2)) = q11EdgeS001G012082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P06LogY ^ 2) 0 q11EdgeS001G012082P06LogP0 q11EdgeS001G012082P06LogP1 q11EdgeS001G012082P06LogP0_exact hBridge19
theorem q11EdgeS001G012082P06LogP2_exact : (q11EdgeS001G012082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P06LogP2 := by
  have hBridge1 : q11EdgeS001G012082P06LogP2 = N3.frac (143688986535370082374367285140029687601) (89064452081186287428173536161582627774011000625) := rfl
  have hBridge2 : q11EdgeS001G012082P06LogP1 = N3.frac (11987034100867907449) (298436680187248912220025) := rfl
  have hBridge3 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt4 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge8 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge10 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge9.trans hBridge8
  have hInt11 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89064452081186287428173536161582627774011000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11987034100867907449 : Int) * (11987034100867907449 : Int) * (89064452081186287428173536161582627774011000625 : Int) = (143688986535370082374367285140029687601 : Int) * 298436680187248912220025 * 298436680187248912220025 := rfl
  have hBridge15 : (q11EdgeS001G012082P06LogP1 * (q11EdgeS001G012082P06LogY ^ 2)) = N3.frac (143688986535370082374367285140029687601) (89064452081186287428173536161582627774011000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89064452081186287428173536161582627774011000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89064452081186287428173536161582627774011000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143688986535370082374367285140029687601 : Int) * 89064452081186287428173536161582627774011000625 = (143688986535370082374367285140029687601 : Int) * 89064452081186287428173536161582627774011000625 := rfl
  have hBridge19 : (q11EdgeS001G012082P06LogP1 * (q11EdgeS001G012082P06LogY ^ 2)) = q11EdgeS001G012082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P06LogY ^ 2) 1 q11EdgeS001G012082P06LogP1 q11EdgeS001G012082P06LogP2 q11EdgeS001G012082P06LogP1_exact hBridge19
theorem q11EdgeS001G012082P06LogP3_exact : (q11EdgeS001G012082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P06LogP3 := by
  have hBridge1 : q11EdgeS001G012082P06LogP3 = N3.frac (1722404781518630775294658009362416113720472968050050839849) (26580099401805547851264522655330448663384518852739684419039340412515625) := rfl
  have hBridge2 : q11EdgeS001G012082P06LogP2 = N3.frac (143688986535370082374367285140029687601) (89064452081186287428173536161582627774011000625) := rfl
  have hBridge3 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt4 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge8 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge10 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge9.trans hBridge8
  have hInt11 : (89064452081186287428173536161582627774011000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26580099401805547851264522655330448663384518852739684419039340412515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143688986535370082374367285140029687601 : Int) * (11987034100867907449 : Int) * (26580099401805547851264522655330448663384518852739684419039340412515625 : Int) = (1722404781518630775294658009362416113720472968050050839849 : Int) * 89064452081186287428173536161582627774011000625 * 298436680187248912220025 := rfl
  have hBridge15 : (q11EdgeS001G012082P06LogP2 * (q11EdgeS001G012082P06LogY ^ 2)) = N3.frac (1722404781518630775294658009362416113720472968050050839849) (26580099401805547851264522655330448663384518852739684419039340412515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26580099401805547851264522655330448663384518852739684419039340412515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26580099401805547851264522655330448663384518852739684419039340412515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1722404781518630775294658009362416113720472968050050839849 : Int) * 26580099401805547851264522655330448663384518852739684419039340412515625 = (1722404781518630775294658009362416113720472968050050839849 : Int) * 26580099401805547851264522655330448663384518852739684419039340412515625 := rfl
  have hBridge19 : (q11EdgeS001G012082P06LogP2 * (q11EdgeS001G012082P06LogY ^ 2)) = q11EdgeS001G012082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P06LogY ^ 2) 2 q11EdgeS001G012082P06LogP2 q11EdgeS001G012082P06LogP3 q11EdgeS001G012082P06LogP2_exact hBridge19
theorem q11EdgeS001G012082P06LogP4_exact : (q11EdgeS001G012082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P06LogP4 := by
  have hBridge1 : q11EdgeS001G012082P06LogP4 = N3.frac (20646524851561764828839740288224280069789940021879799516777379979633653135201) (7932476624521928406000743984637088759395367479738727682246002429363511214865312838513750390625) := rfl
  have hBridge2 : q11EdgeS001G012082P06LogP3 = N3.frac (1722404781518630775294658009362416113720472968050050839849) (26580099401805547851264522655330448663384518852739684419039340412515625) := rfl
  have hBridge3 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt4 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge8 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge10 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge9.trans hBridge8
  have hInt11 : (26580099401805547851264522655330448663384518852739684419039340412515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7932476624521928406000743984637088759395367479738727682246002429363511214865312838513750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1722404781518630775294658009362416113720472968050050839849 : Int) * (11987034100867907449 : Int) * (7932476624521928406000743984637088759395367479738727682246002429363511214865312838513750390625 : Int) = (20646524851561764828839740288224280069789940021879799516777379979633653135201 : Int) * 26580099401805547851264522655330448663384518852739684419039340412515625 * 298436680187248912220025 := rfl
  have hBridge15 : (q11EdgeS001G012082P06LogP3 * (q11EdgeS001G012082P06LogY ^ 2)) = N3.frac (20646524851561764828839740288224280069789940021879799516777379979633653135201) (7932476624521928406000743984637088759395367479738727682246002429363511214865312838513750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7932476624521928406000743984637088759395367479738727682246002429363511214865312838513750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7932476624521928406000743984637088759395367479738727682246002429363511214865312838513750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20646524851561764828839740288224280069789940021879799516777379979633653135201 : Int) * 7932476624521928406000743984637088759395367479738727682246002429363511214865312838513750390625 = (20646524851561764828839740288224280069789940021879799516777379979633653135201 : Int) * 7932476624521928406000743984637088759395367479738727682246002429363511214865312838513750390625 := rfl
  have hBridge19 : (q11EdgeS001G012082P06LogP3 * (q11EdgeS001G012082P06LogY ^ 2)) = q11EdgeS001G012082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P06LogY ^ 2) 3 q11EdgeS001G012082P06LogP3 q11EdgeS001G012082P06LogP4 q11EdgeS001G012082P06LogP3_exact hBridge19
theorem q11EdgeS001G012082P06LogP5_exact : (q11EdgeS001G012082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P06LogP5 := by
  have hBridge1 : q11EdgeS001G012082P06LogP5 = N3.frac (247490597460087585974116705248624494267897650534460831719026676907763594198253813201223152012249) (2367341989485278519837060895781034654063425558297180949620816440785540029641021622691454411528900039978094179697265625) := rfl
  have hBridge2 : q11EdgeS001G012082P06LogP4 = N3.frac (20646524851561764828839740288224280069789940021879799516777379979633653135201) (7932476624521928406000743984637088759395367479738727682246002429363511214865312838513750390625) := rfl
  have hBridge3 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt4 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge8 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge10 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge9.trans hBridge8
  have hInt11 : (7932476624521928406000743984637088759395367479738727682246002429363511214865312838513750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2367341989485278519837060895781034654063425558297180949620816440785540029641021622691454411528900039978094179697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20646524851561764828839740288224280069789940021879799516777379979633653135201 : Int) * (11987034100867907449 : Int) * (2367341989485278519837060895781034654063425558297180949620816440785540029641021622691454411528900039978094179697265625 : Int) = (247490597460087585974116705248624494267897650534460831719026676907763594198253813201223152012249 : Int) * 7932476624521928406000743984637088759395367479738727682246002429363511214865312838513750390625 * 298436680187248912220025 := rfl
  have hBridge15 : (q11EdgeS001G012082P06LogP4 * (q11EdgeS001G012082P06LogY ^ 2)) = N3.frac (247490597460087585974116705248624494267897650534460831719026676907763594198253813201223152012249) (2367341989485278519837060895781034654063425558297180949620816440785540029641021622691454411528900039978094179697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2367341989485278519837060895781034654063425558297180949620816440785540029641021622691454411528900039978094179697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2367341989485278519837060895781034654063425558297180949620816440785540029641021622691454411528900039978094179697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247490597460087585974116705248624494267897650534460831719026676907763594198253813201223152012249 : Int) * 2367341989485278519837060895781034654063425558297180949620816440785540029641021622691454411528900039978094179697265625 = (247490597460087585974116705248624494267897650534460831719026676907763594198253813201223152012249 : Int) * 2367341989485278519837060895781034654063425558297180949620816440785540029641021622691454411528900039978094179697265625 := rfl
  have hBridge19 : (q11EdgeS001G012082P06LogP4 * (q11EdgeS001G012082P06LogY ^ 2)) = q11EdgeS001G012082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P06LogY ^ 2) 4 q11EdgeS001G012082P06LogP4 q11EdgeS001G012082P06LogP5 q11EdgeS001G012082P06LogP4_exact hBridge19
theorem q11EdgeS001G012082P06LogP6_exact : (q11EdgeS001G012082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P06LogP6 := by
  have hBridge1 : q11EdgeS001G012082P06LogP6 = N3.frac (2966678231398242215151489159254274600565162267845431387398791781950723486310994928633769752150308490233590246342801) (706501684209863642719394858787676465463530685847252100508528631425415087982293018150817813387253784772003745655476228481150649544140869140625) := rfl
  have hBridge2 : q11EdgeS001G012082P06LogP5 = N3.frac (247490597460087585974116705248624494267897650534460831719026676907763594198253813201223152012249) (2367341989485278519837060895781034654063425558297180949620816440785540029641021622691454411528900039978094179697265625) := rfl
  have hBridge3 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hInt4 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge8 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge10 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge9.trans hBridge8
  have hInt11 : (2367341989485278519837060895781034654063425558297180949620816440785540029641021622691454411528900039978094179697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (706501684209863642719394858787676465463530685847252100508528631425415087982293018150817813387253784772003745655476228481150649544140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (247490597460087585974116705248624494267897650534460831719026676907763594198253813201223152012249 : Int) * (11987034100867907449 : Int) * (706501684209863642719394858787676465463530685847252100508528631425415087982293018150817813387253784772003745655476228481150649544140869140625 : Int) = (2966678231398242215151489159254274600565162267845431387398791781950723486310994928633769752150308490233590246342801 : Int) * 2367341989485278519837060895781034654063425558297180949620816440785540029641021622691454411528900039978094179697265625 * 298436680187248912220025 := rfl
  have hBridge15 : (q11EdgeS001G012082P06LogP5 * (q11EdgeS001G012082P06LogY ^ 2)) = N3.frac (2966678231398242215151489159254274600565162267845431387398791781950723486310994928633769752150308490233590246342801) (706501684209863642719394858787676465463530685847252100508528631425415087982293018150817813387253784772003745655476228481150649544140869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706501684209863642719394858787676465463530685847252100508528631425415087982293018150817813387253784772003745655476228481150649544140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (706501684209863642719394858787676465463530685847252100508528631425415087982293018150817813387253784772003745655476228481150649544140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2966678231398242215151489159254274600565162267845431387398791781950723486310994928633769752150308490233590246342801 : Int) * 706501684209863642719394858787676465463530685847252100508528631425415087982293018150817813387253784772003745655476228481150649544140869140625 = (2966678231398242215151489159254274600565162267845431387398791781950723486310994928633769752150308490233590246342801 : Int) * 706501684209863642719394858787676465463530685847252100508528631425415087982293018150817813387253784772003745655476228481150649544140869140625 := rfl
  have hBridge19 : (q11EdgeS001G012082P06LogP5 * (q11EdgeS001G012082P06LogY ^ 2)) = q11EdgeS001G012082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P06LogY ^ 2) 5 q11EdgeS001G012082P06LogP5 q11EdgeS001G012082P06LogP6 q11EdgeS001G012082P06LogP5_exact hBridge19
def q11EdgeS001G012082P06LogPositive : QI := ⟨((748186509709 : Rat) / 1099511627776), ((748186509711 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082P06LogPositive_exact : logPos q11EdgeS001G012082P06LogArgument q11EdgeS001G012082P06LogK = q11EdgeS001G012082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082P06LogArgument q11EdgeS001G012082P06LogK q11EdgeS001G012082P06LogDown q11EdgeS001G012082P06LogUp q11EdgeS001G012082P06LogY q11EdgeS001G012082P06LogH0 q11EdgeS001G012082P06LogP6 q11EdgeS001G012082P06LogPositive
    q11EdgeS001G012082P06LogDown_exact q11EdgeS001G012082P06LogUp_exact q11EdgeS001G012082P06LogY_exact q11EdgeS001G012082P06LogH0_exact q11EdgeS001G012082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P06LogDown = N3.frac (271415677301) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G012082P06LogUp = N3.frac (1085662709205) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P06LogY = N3.frac (-3462229643) (546293584245) := rfl
  have hBridge7 : q11EdgeS001G012082P06LogH0 = N3.frac (60762591270708372477243243630816067726592875136099009919589668897918788314252786203769242432190953191697250339056462356) (60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375) := rfl
  have hBridge8 : q11EdgeS001G012082P06LogP6 = N3.frac (2966678231398242215151489159254274600565162267845431387398791781950723486310994928633769752150308490233590246342801) (706501684209863642719394858787676465463530685847252100508528631425415087982293018150817813387253784772003745655476228481150649544140869140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (271415677301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271415677300 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (546293584245 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546293584244 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3462229643 : Int) * 1 < (0 : Int) * 546293584245 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3462229642 rfl
  have hBridge16 : q11EdgeS001G012082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G012082P06LogY) = N3.frac (3462229643) (546293584245) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3462229643) (546293584245))
  have hInt18 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3462229643 : Int) * (60762591270708372477243243630816067726592875136099009919589668897918788314252786203769242432190953191697250339056462356 : Int) * (33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875 : Int) = (-210374044682939564798996901020082337963705471688799651526554398054929569908247995790031309480384935576719681605473084619656818908 : Int) * 546293584245 * 60761777730122148675817896325046556120961255996294311040267621980162194094119554982413996562575101026104417278896484375 := rfl
  have hBridge22 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogH0) = N3.frac (-210374044682939564798996901020082337963705471688799651526554398054929569908247995790031309480384935576719681605473084619656818908) (33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-210374044682939564798996901020082337963705471688799651526554398054929569908247995790031309480384935576719681605473084619656818908 : Int) * (33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875 : Int) = (-420748089365879129597993802040164675927410943377599303053108796109859139816495991580062618960769871153439363210946169239313637816 : Int) * 1 * 33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogH0)) = N3.frac (-420748089365879129597993802040164675927410943377599303053108796109859139816495991580062618960769871153439363210946169239313637816) (33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (706501684209863642719394858787676465463530685847252100508528631425415087982293018150817813387253784772003745655476228481150649544140869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (385957337342135530163890316184545411753505133704038444570909093252594551800748877979449105253316414280539726344695455769362340761278590742021544189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3462229643 : Int) * (2966678231398242215151489159254274600565162267845431387398791781950723486310994928633769752150308490233590246342801 : Int) * (385957337342135530163890316184545411753505133704038444570909093252594551800748877979449105253316414280539726344695455769362340761278590742021544189453125 : Int) = (10271321313989807535391469502763297296538689356839558291574713569854587219602231358738507126731561046481312145203717961850043 : Int) * 546293584245 * 706501684209863642719394858787676465463530685847252100508528631425415087982293018150817813387253784772003745655476228481150649544140869140625 := rfl
  have hBridge32 : ((-q11EdgeS001G012082P06LogY) * q11EdgeS001G012082P06LogP6) = N3.frac (10271321313989807535391469502763297296538689356839558291574713569854587219602231358738507126731561046481312145203717961850043) (385957337342135530163890316184545411753505133704038444570909093252594551800748877979449105253316414280539726344695455769362340761278590742021544189453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (546293584245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3462229643 : Int) * (-3462229643 : Int) * (298436680187248912220025 : Int) = (11987034100867907449 : Int) * 546293584245 * 546293584245 := rfl
  have hBridge37 : (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) = N3.frac (11987034100867907449) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G012082P06LogY ^ 2) = (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogY) := pow_two q11EdgeS001G012082P06LogY
  have hBridge39 : (q11EdgeS001G012082P06LogY ^ 2) = N3.frac (11987034100867907449) (298436680187248912220025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 298436680187248912220025 - (11987034100867907449 : Int) * 1) * (298436680187248912220025 : Int) = (298424693153148044312576 : Int) * 1 * 298436680187248912220025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G012082P06LogY ^ 2)) = N3.frac (298424693153148044312576) (298436680187248912220025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (385957337342135530163890316184545411753505133704038444570909093252594551800748877979449105253316414280539726344695455769362340761278590742021544189453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (298436680187248912220025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (385941834945575906359194530928740584999043726031148073762559935666708660410870320025659745179330773225523025470121638202891584023516265893068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (298424693153148044312576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10271321313989807535391469502763297296538689356839558291574713569854587219602231358738507126731561046481312145203717961850043 : Int) * 298436680187248912220025 * (385941834945575906359194530928740584999043726031148073762559935666708660410870320025659745179330773225523025470121638202891584023516265893068800000000000 : Int) = (10271321313989807535391469502763297296538689356839558291574713569854587219602231358738507126731561046481312145203717961850043 : Int) * 385957337342135530163890316184545411753505133704038444570909093252594551800748877979449105253316414280539726344695455769362340761278590742021544189453125 * (298424693153148044312576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G012082P06LogY) * q11EdgeS001G012082P06LogP6) / ((1 : Rat) - (q11EdgeS001G012082P06LogY ^ 2))) = N3.frac (10271321313989807535391469502763297296538689356839558291574713569854587219602231358738507126731561046481312145203717961850043) (385941834945575906359194530928740584999043726031148073762559935666708660410870320025659745179330773225523025470121638202891584023516265893068800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (385941834945575906359194530928740584999043726031148073762559935666708660410870320025659745179330773225523025470121638202891584023516265893068800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (192970917472787953179597265464370292499521863015574036881279967833354330205435160012829872589665386612761512735060819101445792011758132946534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10271321313989807535391469502763297296538689356839558291574713569854587219602231358738507126731561046481312145203717961850043 : Int) * (192970917472787953179597265464370292499521863015574036881279967833354330205435160012829872589665386612761512735060819101445792011758132946534400000000000 : Int) = (10271321313989807535391469502763297296538689356839558291574713569854587219602231358738507126731561046481312145203717961850043 : Int) * 1 * 385941834945575906359194530928740584999043726031148073762559935666708660410870320025659745179330773225523025470121638202891584023516265893068800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G012082P06LogY) * q11EdgeS001G012082P06LogP6) / ((1 : Rat) - (q11EdgeS001G012082P06LogY ^ 2)))) = N3.frac (10271321313989807535391469502763297296538689356839558291574713569854587219602231358738507126731561046481312145203717961850043) (192970917472787953179597265464370292499521863015574036881279967833354330205435160012829872589665386612761512735060819101445792011758132946534400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G012082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G012082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G012082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G012082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1085662709205 : Int) * 274877906944 - (271415677301 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G012082P06LogUp - q11EdgeS001G012082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085662709204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (271415677301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1085662709204 : Int) = (1 : Int) * 1099511627776 * (271415677301 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G012082P06LogUp - q11EdgeS001G012082P06LogDown) / q11EdgeS001G012082P06LogDown) = N3.frac (1) (1085662709204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (192970917472787953179597265464370292499521863015574036881279967833354330205435160012829872589665386612761512735060819101445792011758132946534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2971752129080934478965797888151302504492636690439840167971711504633656685163701464197580037880846953836527296119936614162265196981075247376629760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-420748089365879129597993802040164675927410943377599303053108796109859139816495991580062618960769871153439363210946169239313637816 : Int) * 192970917472787953179597265464370292499521863015574036881279967833354330205435160012829872589665386612761512735060819101445792011758132946534400000000000 - (10271321313989807535391469502763297296538689356839558291574713569854587219602231358738507126731561046481312145203717961850043 : Int) * 33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875) * (2971752129080934478965797888151302504492636690439840167971711504633656685163701464197580037880846953836527296119936614162265196981075247376629760000000000 : Int) = (-37668485839135737288007757441095310936306748430523782581294311833764104515588246906530083730486194701305433788344500868302333165593672581595016079882867 : Int) * 33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875 * 192970917472787953179597265464370292499521863015574036881279967833354330205435160012829872589665386612761512735060819101445792011758132946534400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P06LogY) * q11EdgeS001G012082P06LogP6) / ((1 : Rat) - (q11EdgeS001G012082P06LogY ^ 2))))) = N3.frac (-37668485839135737288007757441095310936306748430523782581294311833764104515588246906530083730486194701305433788344500868302333165593672581595016079882867) (2971752129080934478965797888151302504492636690439840167971711504633656685163701464197580037880846953836527296119936614162265196981075247376629760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G012082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2971752129080934478965797888151302504492636690439840167971711504633656685163701464197580037880846953836527296119936614162265196981075247376629760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (145105084427780003855751850007387817602179525900382820701743725812190267830258860556522462787150730167799184380856279988391855321341564813312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-37668485839135737288007757441095310936306748430523782581294311833764104515588246906530083730486194701305433788344500868302333165593672581595016079882867 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2971752129080934478965797888151302504492636690439840167971711504633656685163701464197580037880846953836527296119936614162265196981075247376629760000000000) * (145105084427780003855751850007387817602179525900382820701743725812190267830258860556522462787150730167799184380856279988391855321341564813312000000000000000000000 : Int) = (98739898620914485058630700480514785645550192544046917662379247365994004475533729646974260352443649867963235891319858255842975658862308519262545588567417065324729 : Int) * 2971752129080934478965797888151302504492636690439840167971711504633656685163701464197580037880846953836527296119936614162265196981075247376629760000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P06LogY) * q11EdgeS001G012082P06LogP6) / ((1 : Rat) - (q11EdgeS001G012082P06LogY ^ 2))))) + ((q11EdgeS001G012082P06LogK : Rat) * L2.lo)) = N3.frac (98739898620914485058630700480514785645550192544046917662379247365994004475533729646974260352443649867963235891319858255842975658862308519262545588567417065324729) (145105084427780003855751850007387817602179525900382820701743725812190267830258860556522462787150730167799184380856279988391855321341564813312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (192970917472787953179597265464370292499521863015574036881279967833354330205435160012829872589665386612761512735060819101445792011758132946534400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14858760645404672394828989440756512522463183452199200839858557523168283425818507320987900189404234769182636480599683070811325984905376236883148800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-420748089365879129597993802040164675927410943377599303053108796109859139816495991580062618960769871153439363210946169239313637816 : Int) * 192970917472787953179597265464370292499521863015574036881279967833354330205435160012829872589665386612761512735060819101445792011758132946534400000000000 + (10271321313989807535391469502763297296538689356839558291574713569854587219602231358738507126731561046481312145203717961850043 : Int) * 33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875) * (14858760645404672394828989440756512522463183452199200839858557523168283425818507320987900189404234769182636480599683070811325984905376236883148800000000000 : Int) = (-188342429195678686440038785623693072327103381702332609480923775501862361624649257630144528894824541687783539695992406824851264669846292546602514274507713 : Int) * 33193769341286448901773339140325496709813468312992617616090673735565549298119942568887290124624261366543559424915470247548388671875 * 192970917472787953179597265464370292499521863015574036881279967833354330205435160012829872589665386612761512735060819101445792011758132946534400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P06LogY) * q11EdgeS001G012082P06LogP6) / ((1 : Rat) - (q11EdgeS001G012082P06LogY ^ 2))))) = N3.frac (-188342429195678686440038785623693072327103381702332609480923775501862361624649257630144528894824541687783539695992406824851264669846292546602514274507713) (14858760645404672394828989440756512522463183452199200839858557523168283425818507320987900189404234769182636480599683070811325984905376236883148800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14858760645404672394828989440756512522463183452199200839858557523168283425818507320987900189404234769182636480599683070811325984905376236883148800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085662709204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14858760645404672394828989440756512522463183452199200839858557523168283425818507320987900189404234769182636480599683070811325984905376236883148800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-188342429195678686440038785623693072327103381702332609480923775501862361624649257630144528894824541687783539695992406824851264669846292546602514274507713 : Int) * 1085662709204 + (1 : Int) * 14858760645404672394828989440756512522463183452199200839858557523168283425818507320987900189404234769182636480599683070811325984905376236883148800000000000) * (14858760645404672394828989440756512522463183452199200839858557523168283425818507320987900189404234769182636480599683070811325984905376236883148800000000000 : Int) = (-188342429181992335679866680605988277957911564438626582409118759385010240626422679745373241763422704421032342877676164621064591491188882608375314274507713 : Int) * 14858760645404672394828989440756512522463183452199200839858557523168283425818507320987900189404234769182636480599683070811325984905376236883148800000000000 * 1085662709204 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P06LogY) * q11EdgeS001G012082P06LogP6) / ((1 : Rat) - (q11EdgeS001G012082P06LogY ^ 2))))) + ((q11EdgeS001G012082P06LogUp - q11EdgeS001G012082P06LogDown) / q11EdgeS001G012082P06LogDown)) = N3.frac (-188342429181992335679866680605988277957911564438626582409118759385010240626422679745373241763422704421032342877676164621064591491188882608375314274507713) (14858760645404672394828989440756512522463183452199200839858557523168283425818507320987900189404234769182636480599683070811325984905376236883148800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G012082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14858760645404672394828989440756512522463183452199200839858557523168283425818507320987900189404234769182636480599683070811325984905376236883148800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (145105084427780003855751850007387817602179525900382820701743725812190267830258860556522462787150730167799184380856279988391855321341564813312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-188342429181992335679866680605988277957911564438626582409118759385010240626422679745373241763422704421032342877676164621064591491188882608375314274507713 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14858760645404672394828989440756512522463183452199200839858557523168283425818507320987900189404234769182636480599683070811325984905376236883148800000000000) * (145105084427780003855751850007387817602179525900382820701743725812190267830258860556522462787150730167799184380856279988391855321341564813312000000000000000000000 : Int) = (98739898621048140827918111293453193351785067223292511832494637827283159580918271759380954300830630106307793764888711522343265803563276911551716409952299860606791 : Int) * 14858760645404672394828989440756512522463183452199200839858557523168283425818507320987900189404234769182636480599683070811325984905376236883148800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P06LogY) * q11EdgeS001G012082P06LogP6) / ((1 : Rat) - (q11EdgeS001G012082P06LogY ^ 2))))) + ((q11EdgeS001G012082P06LogUp - q11EdgeS001G012082P06LogDown) / q11EdgeS001G012082P06LogDown)) + ((q11EdgeS001G012082P06LogK : Rat) * L2.hi)) = N3.frac (98739898621048140827918111293453193351785067223292511832494637827283159580918271759380954300830630106307793764888711522343265803563276911551716409952299860606791) (145105084427780003855751850007387817602179525900382820701743725812190267830258860556522462787150730167799184380856279988391855321341564813312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (145105084427780003855751850007387817602179525900382820701743725812190267830258860556522462787150730167799184380856279988391855321341564813312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748186509709 : Int) * 145105084427780003855751850007387817602179525900382820701743725812190267830258860556522462787150730167799184380856279988391855321341564813312000000000000000000000 ≤ (98739898620914485058630700480514785645550192544046917662379247365994004475533729646974260352443649867963235891319858255842975658862308519262545588567417065324729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68414460374333321930740219433198220587456769696062762813700556611438912781108085913795948502341304659555298686937161053798923167162290748960713411073708816072704 rfl
  have hInt115 : (98739898620914485058630700480514785645550192544046917662379247365994004475533729646974260352443649867963235891319858255842975658862308519262545588567417065324729 : Int) * 1099511627776 < ((748186509709 : Int)+1) * 145105084427780003855751850007387817602179525900382820701743725812190267830258860556522462787150730167799184380856279988391855321341564813312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76690624053446681925011630574189597014722756204320057888043169200751355049150774642726514284809425508243885693919118934592932154179274064351286588926291183927295 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P06LogY) * q11EdgeS001G012082P06LogP6) / ((1 : Rat) - (q11EdgeS001G012082P06LogY ^ 2))))) + ((q11EdgeS001G012082P06LogK : Rat) * L2.lo))) = N3.frac (748186509709) 1099511627776 := root129_rdn_cert (748186509709 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (145105084427780003855751850007387817602179525900382820701743725812190267830258860556522462787150730167799184380856279988391855321341564813312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748186509711 : Int)-1) * 145105084427780003855751850007387817602179525900382820701743725812190267830258860556522462787150730167799184380856279988391855321341564813312000000000000000000000 < (98739898621048140827918111293453193351785067223292511832494637827283159580918271759380954300830630106307793764888711522343265803563276911551716409952299860606791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70265448397407888593320468137659885741966373455548761953819276136347365391554853466890657142559853610483175769509628841859405615212662653864146250630671489826815 rfl
  have hInt119 : (98739898621048140827918111293453193351785067223292511832494637827283159580918271759380954300830630106307793764888711522343265803563276911551716409952299860606791 : Int) * 1099511627776 ≤ (748186509711 : Int) * 145105084427780003855751850007387817602179525900382820701743725812190267830258860556522462787150730167799184380856279988391855321341564813312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74839636030372115262431381869727931860213152444834058747924449675842902438704007089631805644590876557316008611346651146532449706128902159447853749369328510173184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P06LogY) * q11EdgeS001G012082P06LogP6) / ((1 : Rat) - (q11EdgeS001G012082P06LogY ^ 2))))) + ((q11EdgeS001G012082P06LogUp - q11EdgeS001G012082P06LogDown) / q11EdgeS001G012082P06LogDown)) + ((q11EdgeS001G012082P06LogK : Rat) * L2.hi))) = N3.frac (748186509711) 1099511627776 := root129_rup_cert (748186509711 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G012082P06LogPositive.lo = N3.frac (748186509709) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G012082P06LogPositive.hi = N3.frac (748186509711) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748186509709 : Int) * 1099511627776 = (748186509709 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P06LogY) * q11EdgeS001G012082P06LogP6) / ((1 : Rat) - (q11EdgeS001G012082P06LogY ^ 2))))) + ((q11EdgeS001G012082P06LogK : Rat) * L2.lo))) = q11EdgeS001G012082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748186509711 : Int) * 1099511627776 = (748186509711 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G012082P06LogY * q11EdgeS001G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P06LogY) * q11EdgeS001G012082P06LogP6) / ((1 : Rat) - (q11EdgeS001G012082P06LogY ^ 2))))) + ((q11EdgeS001G012082P06LogUp - q11EdgeS001G012082P06LogDown) / q11EdgeS001G012082P06LogDown)) + ((q11EdgeS001G012082P06LogK : Rat) * L2.hi))) = q11EdgeS001G012082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G012082P06LogValue : QI := ⟨((748186509709 : Rat) / 1099511627776), ((748186509711 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082P06LogValue_exact : logI q11EdgeS001G012082P06LogArgument = q11EdgeS001G012082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082P06LogArgument q11EdgeS001G012082P06LogK q11EdgeS001G012082P06LogPositive q11EdgeS001G012082P06LogValue q11EdgeS001G012082P06LogK_exact q11EdgeS001G012082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P06LogArgument = N3.frac (49530628211023861724616247534044157402523841) (25081225129749536167070217430032246025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt7 : (0 : Int) * 25081225129749536167070217430032246025000000 < (49530628211023861724616247534044157402523841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49530628211023861724616247534044157402523840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P06LogPositive.lo = N3.frac (748186509709) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G012082P06LogPositive.hi = N3.frac (748186509711) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G012082P06LogValue.lo = N3.frac (748186509709) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G012082P06LogValue.hi = N3.frac (748186509711) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748186509709 : Int) * 1099511627776 = (748186509709 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G012082P06LogPositive.lo = q11EdgeS001G012082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748186509711 : Int) * 1099511627776 = (748186509711 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G012082P06LogPositive.hi = q11EdgeS001G012082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082P06AtanMagnitude : Rat := ((2340888353914386120907 : Rat) / 153768816950000000000)
def q11EdgeS001G012082P06AtanReduced : Rat := ((153768816950000000000 : Rat) / 2340888353914386120907)
def q11EdgeS001G012082P06AtanRatio : Rat := ((153768816950000000000 : Rat) / 2340888353914386120907)
def q11EdgeS001G012082P06AtanDown : Rat := ((72224974737 : Rat) / 1099511627776)
def q11EdgeS001G012082P06AtanUp : Rat := ((36112487369 : Rat) / 549755813888)
def q11EdgeS001G012082P06AtanIndex : Nat := 0
theorem q11EdgeS001G012082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082P06AtanArgument = q11EdgeS001G012082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082P06AtanArgument = N3.frac (2340888353914386120907) (153768816950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (153768816950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153768816949999999999 rfl
  have hInt5 : (0 : Int) * 153768816950000000000 ≤ (2340888353914386120907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2340888353914386120907 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082P06AtanMagnitude = N3.frac (2340888353914386120907) (153768816950000000000) := rfl
  have hInt8 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2340888353914386120907 : Int) * 153768816950000000000 = (2340888353914386120907 : Int) * 153768816950000000000 := rfl
  have hBridge11 : q11EdgeS001G012082P06AtanArgument = q11EdgeS001G012082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082P06AtanMagnitude = q11EdgeS001G012082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G012082P06AtanMagnitude = N3.frac (2340888353914386120907) (153768816950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (153768816950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153768816949999999999 rfl
  have hInt5 : (1 : Int) * 153768816950000000000 < (2340888353914386120907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2187119536964386120906 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2340888353914386120907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2340888353914386120907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 153768816950000000000 * (2340888353914386120907 : Int) = (153768816950000000000 : Int) * 1 * (2340888353914386120907 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082P06AtanMagnitude) = N3.frac (153768816950000000000) (2340888353914386120907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082P06AtanReduced = N3.frac (153768816950000000000) (2340888353914386120907) := rfl
  have hInt14 : (2340888353914386120907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2340888353914386120907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (153768816950000000000 : Int) * 2340888353914386120907 = (153768816950000000000 : Int) * 2340888353914386120907 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082P06AtanMagnitude) = q11EdgeS001G012082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082P06AtanIndex_exact : atIdx q11EdgeS001G012082P06AtanReduced = q11EdgeS001G012082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G012082P06AtanReduced = N3.frac (153768816950000000000) (2340888353914386120907) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2340888353914386120907 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2340888353914386120906 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (153768816950000000000 : Int) * 8 < (1 : Int) * 2340888353914386120907 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1110737818314386120906 rfl
  have hBridge13 : q11EdgeS001G012082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082P06AtanIndex]
theorem q11EdgeS001G012082P06AtanRatio_exact : (q11EdgeS001G012082P06AtanReduced - (q11EdgeS001G012082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082P06AtanReduced * ((q11EdgeS001G012082P06AtanIndex : Rat) / 4)) = q11EdgeS001G012082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G012082P06AtanReduced = N3.frac (153768816950000000000) (2340888353914386120907) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2340888353914386120907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2340888353914386120907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((153768816950000000000 : Int) * 1 - (0 : Int) * 2340888353914386120907) * (2340888353914386120907 : Int) = (153768816950000000000 : Int) * 2340888353914386120907 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082P06AtanReduced - ((q11EdgeS001G012082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (153768816950000000000) (2340888353914386120907) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2340888353914386120907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153768816950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2340888353914386120907 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082P06AtanReduced * ((q11EdgeS001G012082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082P06AtanReduced * ((q11EdgeS001G012082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2340888353914386120907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2340888353914386120907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (153768816950000000000 : Int) * 1 * (2340888353914386120907 : Int) = (153768816950000000000 : Int) * 2340888353914386120907 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P06AtanReduced - ((q11EdgeS001G012082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P06AtanReduced * ((q11EdgeS001G012082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (153768816950000000000) (2340888353914386120907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082P06AtanRatio = N3.frac (153768816950000000000) (2340888353914386120907) := rfl
  have hInt35 : (2340888353914386120907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2340888353914386120907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (153768816950000000000 : Int) * 2340888353914386120907 = (153768816950000000000 : Int) * 2340888353914386120907 := rfl
  have hBridge38 : ((q11EdgeS001G012082P06AtanReduced - ((q11EdgeS001G012082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P06AtanReduced * ((q11EdgeS001G012082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082P06AtanDown_exact : rdn q11EdgeS001G012082P06AtanRatio = q11EdgeS001G012082P06AtanDown := by
  have hBridge1 : q11EdgeS001G012082P06AtanRatio = N3.frac (153768816950000000000) (2340888353914386120907) := rfl
  have hInt2 : 0 < (2340888353914386120907 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (72224974737 : Int) * 2340888353914386120907 ≤ (153768816950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2280226959828497473541 rfl
  have hInt4 : (153768816950000000000 : Int) * 1099511627776 < ((72224974737 : Int)+1) * 2340888353914386120907 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60661394085888647365 rfl
  have hBridge5 : (rdn q11EdgeS001G012082P06AtanRatio) = N3.frac (72224974737) 1099511627776 := root129_rdn_cert (72224974737 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72224974737 : Int) * 1099511627776 = (72224974737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082P06AtanRatio) = q11EdgeS001G012082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082P06AtanUp_exact : rup q11EdgeS001G012082P06AtanRatio = q11EdgeS001G012082P06AtanUp := by
  have hBridge1 : q11EdgeS001G012082P06AtanRatio = N3.frac (153768816950000000000) (2340888353914386120907) := rfl
  have hInt2 : 0 < (2340888353914386120907 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((72224974738 : Int)-1) * 2340888353914386120907 < (153768816950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2280226959828497473540 rfl
  have hInt4 : (153768816950000000000 : Int) * 1099511627776 ≤ (72224974738 : Int) * 2340888353914386120907 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60661394085888647366 rfl
  have hBridge5 : (rup q11EdgeS001G012082P06AtanRatio) = N3.frac (72224974738) 1099511627776 := root129_rup_cert (72224974738 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P06AtanUp = N3.frac (36112487369) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (72224974738 : Int) * 549755813888 = (36112487369 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082P06AtanRatio) = q11EdgeS001G012082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082P06AtanH0 : Rat := ((992739969949745742734215300264845804179633148236964668543039970162842887408857403931221956361437348176453277902558540853757 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G012082P06AtanH1 : Rat := ((820232499443470283455594612566243259940884649692858680646746991383659765395655485081597079745072361 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G012082P06AtanH2 : Rat := ((135629314738744894202581111494054121925477719668258772016977144754693754557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G012082P06AtanH3 : Rat := ((16022754611812750861243483527777808866823169842631 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G012082P06AtanH4 : Rat := ((13251235992979078327795415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G012082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P06AtanP1 : Rat := ((5216446975760288219169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G012082P06AtanP2 : Rat := ((27211319050918656987602572303757169379050561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G012082P06AtanP3 : Rat := ((141946402969612944516504479750734385149458027335517623558700403809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G012082P06AtanP4 : Rat := ((740455884490888639275174909777330732079871916289043820980403872458995778122945794414721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G012082P06AtanP5 : Rat := ((3862548859336405343201636840464671184038180344732776744300681884486008838165453072486827163490861215727986849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G012082P06AtanP6 : Rat := ((20148781316011742553636143208963200326668382756757289223557781846873163333899688857943572321798782723270641908417793230339661708481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G012082P06AtanH6_exact : hsum (-q11EdgeS001G012082P06AtanDown ^ 2) 6 0 = q11EdgeS001G012082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72224974737 : Int) * (72224974737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06AtanDown ^ 2) = (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) := pow_two q11EdgeS001G012082P06AtanDown
  have hBridge8 : (q11EdgeS001G012082P06AtanDown ^ 2) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P06AtanDown ^ 2)) = N3.frac (-5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082P06AtanH5_exact : hsum (-q11EdgeS001G012082P06AtanDown ^ 2) 5 1 = q11EdgeS001G012082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72224974737 : Int) * (72224974737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06AtanDown ^ 2) = (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) := pow_two q11EdgeS001G012082P06AtanDown
  have hBridge8 : (q11EdgeS001G012082P06AtanDown ^ 2) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P06AtanDown ^ 2)) = N3.frac (-5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5216446975760288219169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH6)) = q11EdgeS001G012082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P06AtanDown ^ 2) 5 0 q11EdgeS001G012082P06AtanH6 q11EdgeS001G012082P06AtanH5 q11EdgeS001G012082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4356a6cd13dad88d : q11EdgeS001G012082P06AtanH4 = N3.frac (13251235992979078327795415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanH4_exact : hsum (-q11EdgeS001G012082P06AtanDown ^ 2) 4 2 = q11EdgeS001G012082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72224974737 : Int) * (72224974737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06AtanDown ^ 2) = (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) := pow_two q11EdgeS001G012082P06AtanDown
  have hBridge8 : (q11EdgeS001G012082P06AtanDown ^ 2) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P06AtanDown ^ 2)) = N3.frac (-5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P06AtanH4 = N3.frac (13251235992979078327795415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4356a6cd13dad88d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5216446975760288219169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5216446975760288219169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH5) = N3.frac (-5216446975760288219169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5216446975760288219169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13251235992979078327795415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH5)) = N3.frac (13251235992979078327795415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13251235992979078327795415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13251235992979078327795415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH5)) = q11EdgeS001G012082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P06AtanDown ^ 2) 4 1 q11EdgeS001G012082P06AtanH5 q11EdgeS001G012082P06AtanH4 q11EdgeS001G012082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_22fe48de3aa035f5 : q11EdgeS001G012082P06AtanH3 = N3.frac (16022754611812750861243483527777808866823169842631) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanH3_exact : hsum (-q11EdgeS001G012082P06AtanDown ^ 2) 3 3 = q11EdgeS001G012082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72224974737 : Int) * (72224974737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06AtanDown ^ 2) = (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) := pow_two q11EdgeS001G012082P06AtanDown
  have hBridge8 : (q11EdgeS001G012082P06AtanDown ^ 2) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P06AtanDown ^ 2)) = N3.frac (-5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P06AtanH3 = N3.frac (16022754611812750861243483527777808866823169842631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_22fe48de3aa035f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P06AtanH4 = N3.frac (13251235992979078327795415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4356a6cd13dad88d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5216446975760288219169 : Int) * (13251235992979078327795415 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7680485546740176999578518871614907056012590015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH4) = N3.frac (-7680485546740176999578518871614907056012590015) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7680485546740176999578518871614907056012590015 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16022754611812750861243483527777808866823169842631 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH4)) = N3.frac (16022754611812750861243483527777808866823169842631) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16022754611812750861243483527777808866823169842631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16022754611812750861243483527777808866823169842631 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH4)) = q11EdgeS001G012082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P06AtanDown ^ 2) 3 2 q11EdgeS001G012082P06AtanH4 q11EdgeS001G012082P06AtanH3 q11EdgeS001G012082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_86115b2d1aa116e4 : q11EdgeS001G012082P06AtanH2 = N3.frac (135629314738744894202581111494054121925477719668258772016977144754693754557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanH2_exact : hsum (-q11EdgeS001G012082P06AtanDown ^ 2) 2 4 = q11EdgeS001G012082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72224974737 : Int) * (72224974737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06AtanDown ^ 2) = (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) := pow_two q11EdgeS001G012082P06AtanDown
  have hBridge8 : (q11EdgeS001G012082P06AtanDown ^ 2) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P06AtanDown ^ 2)) = N3.frac (-5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P06AtanH2 = N3.frac (135629314738744894202581111494054121925477719668258772016977144754693754557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86115b2d1aa116e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P06AtanH3 = N3.frac (16022754611812750861243483527777808866823169842631) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_22fe48de3aa035f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5216446975760288219169 : Int) * (16022754611812750861243483527777808866823169842631 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-83581849838139835066559212630120758647708078232777551677306548967593639 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH3) = N3.frac (-83581849838139835066559212630120758647708078232777551677306548967593639) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-83581849838139835066559212630120758647708078232777551677306548967593639 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135629314738744894202581111494054121925477719668258772016977144754693754557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH3)) = N3.frac (135629314738744894202581111494054121925477719668258772016977144754693754557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135629314738744894202581111494054121925477719668258772016977144754693754557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135629314738744894202581111494054121925477719668258772016977144754693754557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH3)) = q11EdgeS001G012082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P06AtanDown ^ 2) 2 3 q11EdgeS001G012082P06AtanH3 q11EdgeS001G012082P06AtanH2 q11EdgeS001G012082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e2f7a415c068d271 : q11EdgeS001G012082P06AtanH1 = N3.frac (820232499443470283455594612566243259940884649692858680646746991383659765395655485081597079745072361) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanH1_exact : hsum (-q11EdgeS001G012082P06AtanDown ^ 2) 1 5 = q11EdgeS001G012082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72224974737 : Int) * (72224974737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06AtanDown ^ 2) = (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) := pow_two q11EdgeS001G012082P06AtanDown
  have hBridge8 : (q11EdgeS001G012082P06AtanDown ^ 2) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P06AtanDown ^ 2)) = N3.frac (-5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P06AtanH1 = N3.frac (820232499443470283455594612566243259940884649692858680646746991383659765395655485081597079745072361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2f7a415c068d271
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P06AtanH2 = N3.frac (135629314738744894202581111494054121925477719668258772016977144754693754557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86115b2d1aa116e4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5216446975760288219169 : Int) * (135629314738744894202581111494054121925477719668258772016977144754693754557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-707503128693366088829581436344768060385530471484211927621342542631609676630375559081107908503133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH2) = N3.frac (-707503128693366088829581436344768060385530471484211927621342542631609676630375559081107908503133) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-707503128693366088829581436344768060385530471484211927621342542631609676630375559081107908503133 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820232499443470283455594612566243259940884649692858680646746991383659765395655485081597079745072361 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH2)) = N3.frac (820232499443470283455594612566243259940884649692858680646746991383659765395655485081597079745072361) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820232499443470283455594612566243259940884649692858680646746991383659765395655485081597079745072361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820232499443470283455594612566243259940884649692858680646746991383659765395655485081597079745072361 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH2)) = q11EdgeS001G012082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P06AtanDown ^ 2) 1 4 q11EdgeS001G012082P06AtanH2 q11EdgeS001G012082P06AtanH1 q11EdgeS001G012082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_46f7bd2e72e860c1 : q11EdgeS001G012082P06AtanH0 = N3.frac (992739969949745742734215300264845804179633148236964668543039970162842887408857403931221956361437348176453277902558540853757) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanH0_exact : hsum (-q11EdgeS001G012082P06AtanDown ^ 2) 0 6 = q11EdgeS001G012082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (72224974737 : Int) * (72224974737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P06AtanDown ^ 2) = (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) := pow_two q11EdgeS001G012082P06AtanDown
  have hBridge8 : (q11EdgeS001G012082P06AtanDown ^ 2) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P06AtanDown ^ 2)) = N3.frac (-5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P06AtanH0 = N3.frac (992739969949745742734215300264845804179633148236964668543039970162842887408857403931221956361437348176453277902558540853757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46f7bd2e72e860c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P06AtanH1 = N3.frac (820232499443470283455594612566243259940884649692858680646746991383659765395655485081597079745072361) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2f7a415c068d271
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5216446975760288219169 : Int) * (820232499443470283455594612566243259940884649692858680646746991383659765395655485081597079745072361 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1426233113714064283313580956313767437303582002286383896763882105306447067626456001191504651415716926369443306949244096003 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH1) = N3.frac (-1426233113714064283313580956313767437303582002286383896763882105306447067626456001191504651415716926369443306949244096003) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1426233113714064283313580956313767437303582002286383896763882105306447067626456001191504651415716926369443306949244096003 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992739969949745742734215300264845804179633148236964668543039970162842887408857403931221956361437348176453277902558540853757 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH1)) = N3.frac (992739969949745742734215300264845804179633148236964668543039970162842887408857403931221956361437348176453277902558540853757) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992739969949745742734215300264845804179633148236964668543039970162842887408857403931221956361437348176453277902558540853757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992739969949745742734215300264845804179633148236964668543039970162842887408857403931221956361437348176453277902558540853757 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P06AtanDown ^ 2)) * q11EdgeS001G012082P06AtanH1)) = q11EdgeS001G012082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P06AtanDown ^ 2) 0 5 q11EdgeS001G012082P06AtanH1 q11EdgeS001G012082P06AtanH0 q11EdgeS001G012082P06AtanH1_exact hBridge33
theorem q11EdgeS001G012082P06AtanP0_exact : (q11EdgeS001G012082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G012082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d4dd295d3d6d2cbf : q11EdgeS001G012082P06AtanP1 = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanP1_exact : (q11EdgeS001G012082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G012082P06AtanP1 = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4dd295d3d6d2cbf
  have hBridge2 : q11EdgeS001G012082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72224974737 : Int) * (72224974737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P06AtanDown ^ 2) = (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) := pow_two q11EdgeS001G012082P06AtanDown
  have hBridge10 : (q11EdgeS001G012082P06AtanDown ^ 2) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5216446975760288219169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P06AtanP0 * (q11EdgeS001G012082P06AtanDown ^ 2)) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5216446975760288219169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5216446975760288219169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P06AtanP0 * (q11EdgeS001G012082P06AtanDown ^ 2)) = q11EdgeS001G012082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P06AtanDown ^ 2) 0 q11EdgeS001G012082P06AtanP0 q11EdgeS001G012082P06AtanP1 q11EdgeS001G012082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_467c0d8fdcac54c3 : q11EdgeS001G012082P06AtanP2 = N3.frac (27211319050918656987602572303757169379050561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanP2_exact : (q11EdgeS001G012082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G012082P06AtanP2 = N3.frac (27211319050918656987602572303757169379050561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_467c0d8fdcac54c3
  have hBridge2 : q11EdgeS001G012082P06AtanP1 = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d4dd295d3d6d2cbf
  have hBridge3 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72224974737 : Int) * (72224974737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P06AtanDown ^ 2) = (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) := pow_two q11EdgeS001G012082P06AtanDown
  have hBridge10 : (q11EdgeS001G012082P06AtanDown ^ 2) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5216446975760288219169 : Int) * (5216446975760288219169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (27211319050918656987602572303757169379050561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P06AtanP1 * (q11EdgeS001G012082P06AtanDown ^ 2)) = N3.frac (27211319050918656987602572303757169379050561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27211319050918656987602572303757169379050561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (27211319050918656987602572303757169379050561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P06AtanP1 * (q11EdgeS001G012082P06AtanDown ^ 2)) = q11EdgeS001G012082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P06AtanDown ^ 2) 1 q11EdgeS001G012082P06AtanP1 q11EdgeS001G012082P06AtanP2 q11EdgeS001G012082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_820787753e1f55df : q11EdgeS001G012082P06AtanP3 = N3.frac (141946402969612944516504479750734385149458027335517623558700403809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanP3_exact : (q11EdgeS001G012082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G012082P06AtanP3 = N3.frac (141946402969612944516504479750734385149458027335517623558700403809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_820787753e1f55df
  have hBridge2 : q11EdgeS001G012082P06AtanP2 = N3.frac (27211319050918656987602572303757169379050561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_467c0d8fdcac54c3
  have hBridge3 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72224974737 : Int) * (72224974737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P06AtanDown ^ 2) = (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) := pow_two q11EdgeS001G012082P06AtanDown
  have hBridge10 : (q11EdgeS001G012082P06AtanDown ^ 2) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27211319050918656987602572303757169379050561 : Int) * (5216446975760288219169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (141946402969612944516504479750734385149458027335517623558700403809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P06AtanP2 * (q11EdgeS001G012082P06AtanDown ^ 2)) = N3.frac (141946402969612944516504479750734385149458027335517623558700403809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141946402969612944516504479750734385149458027335517623558700403809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (141946402969612944516504479750734385149458027335517623558700403809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P06AtanP2 * (q11EdgeS001G012082P06AtanDown ^ 2)) = q11EdgeS001G012082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P06AtanDown ^ 2) 2 q11EdgeS001G012082P06AtanP2 q11EdgeS001G012082P06AtanP3 q11EdgeS001G012082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b2d18708ab116fc7 : q11EdgeS001G012082P06AtanP4 = N3.frac (740455884490888639275174909777330732079871916289043820980403872458995778122945794414721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanP4_exact : (q11EdgeS001G012082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G012082P06AtanP4 = N3.frac (740455884490888639275174909777330732079871916289043820980403872458995778122945794414721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2d18708ab116fc7
  have hBridge2 : q11EdgeS001G012082P06AtanP3 = N3.frac (141946402969612944516504479750734385149458027335517623558700403809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_820787753e1f55df
  have hBridge3 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72224974737 : Int) * (72224974737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P06AtanDown ^ 2) = (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) := pow_two q11EdgeS001G012082P06AtanDown
  have hBridge10 : (q11EdgeS001G012082P06AtanDown ^ 2) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141946402969612944516504479750734385149458027335517623558700403809 : Int) * (5216446975760288219169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (740455884490888639275174909777330732079871916289043820980403872458995778122945794414721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P06AtanP3 * (q11EdgeS001G012082P06AtanDown ^ 2)) = N3.frac (740455884490888639275174909777330732079871916289043820980403872458995778122945794414721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (740455884490888639275174909777330732079871916289043820980403872458995778122945794414721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (740455884490888639275174909777330732079871916289043820980403872458995778122945794414721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P06AtanP3 * (q11EdgeS001G012082P06AtanDown ^ 2)) = q11EdgeS001G012082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P06AtanDown ^ 2) 3 q11EdgeS001G012082P06AtanP3 q11EdgeS001G012082P06AtanP4 q11EdgeS001G012082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d9d42d9c0366ae9a : q11EdgeS001G012082P06AtanP5 = N3.frac (3862548859336405343201636840464671184038180344732776744300681884486008838165453072486827163490861215727986849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanP5_exact : (q11EdgeS001G012082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G012082P06AtanP5 = N3.frac (3862548859336405343201636840464671184038180344732776744300681884486008838165453072486827163490861215727986849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9d42d9c0366ae9a
  have hBridge2 : q11EdgeS001G012082P06AtanP4 = N3.frac (740455884490888639275174909777330732079871916289043820980403872458995778122945794414721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b2d18708ab116fc7
  have hBridge3 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72224974737 : Int) * (72224974737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P06AtanDown ^ 2) = (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) := pow_two q11EdgeS001G012082P06AtanDown
  have hBridge10 : (q11EdgeS001G012082P06AtanDown ^ 2) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (740455884490888639275174909777330732079871916289043820980403872458995778122945794414721 : Int) * (5216446975760288219169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3862548859336405343201636840464671184038180344732776744300681884486008838165453072486827163490861215727986849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P06AtanP4 * (q11EdgeS001G012082P06AtanDown ^ 2)) = N3.frac (3862548859336405343201636840464671184038180344732776744300681884486008838165453072486827163490861215727986849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3862548859336405343201636840464671184038180344732776744300681884486008838165453072486827163490861215727986849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3862548859336405343201636840464671184038180344732776744300681884486008838165453072486827163490861215727986849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P06AtanP4 * (q11EdgeS001G012082P06AtanDown ^ 2)) = q11EdgeS001G012082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P06AtanDown ^ 2) 4 q11EdgeS001G012082P06AtanP4 q11EdgeS001G012082P06AtanP5 q11EdgeS001G012082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_85ef4feea2455fdf : q11EdgeS001G012082P06AtanP6 = N3.frac (20148781316011742553636143208963200326668382756757289223557781846873163333899688857943572321798782723270641908417793230339661708481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanP6_exact : (q11EdgeS001G012082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G012082P06AtanP6 = N3.frac (20148781316011742553636143208963200326668382756757289223557781846873163333899688857943572321798782723270641908417793230339661708481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_85ef4feea2455fdf
  have hBridge2 : q11EdgeS001G012082P06AtanP5 = N3.frac (3862548859336405343201636840464671184038180344732776744300681884486008838165453072486827163490861215727986849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d9d42d9c0366ae9a
  have hBridge3 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (72224974737 : Int) * (72224974737 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5216446975760288219169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P06AtanDown ^ 2) = (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanDown) := pow_two q11EdgeS001G012082P06AtanDown
  have hBridge10 : (q11EdgeS001G012082P06AtanDown ^ 2) = N3.frac (5216446975760288219169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3862548859336405343201636840464671184038180344732776744300681884486008838165453072486827163490861215727986849 : Int) * (5216446975760288219169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (20148781316011742553636143208963200326668382756757289223557781846873163333899688857943572321798782723270641908417793230339661708481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P06AtanP5 * (q11EdgeS001G012082P06AtanDown ^ 2)) = N3.frac (20148781316011742553636143208963200326668382756757289223557781846873163333899688857943572321798782723270641908417793230339661708481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20148781316011742553636143208963200326668382756757289223557781846873163333899688857943572321798782723270641908417793230339661708481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (20148781316011742553636143208963200326668382756757289223557781846873163333899688857943572321798782723270641908417793230339661708481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P06AtanP5 * (q11EdgeS001G012082P06AtanDown ^ 2)) = q11EdgeS001G012082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P06AtanDown ^ 2) 5 q11EdgeS001G012082P06AtanP5 q11EdgeS001G012082P06AtanP6 q11EdgeS001G012082P06AtanP5_exact hBridge19
def q11EdgeS001G012082P06AtanSeries : QI := ⟨((1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447 : Rat) / (5005 * 2 ^ 520)), ((1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G012082P06AtanShifted : QI := ⟨((1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447 : Rat) / (5005 * 2 ^ 520)), ((1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G012082P06AtanPositive : QI := ⟨((493204228983807291616522157703720762401172588594397958969336655669842727677809881132056617952617177920956309793833975377635424890503787609659127566176144960814233211793999923 : Rat) / (95462799072265625 * 2 ^ 520)), ((493204228984105323845355316199823156268988085313173602216589555165027596543902379057201742318029935134394032842531621610269586346903458636550163053370146027008287482137638861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G012082P06AtanValue : QI := ⟨((1654987465555 : Rat) / 1099511627776), ((1654987465557 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a79d31b434133006 : q11EdgeS001G012082P06AtanSeries.lo = N3.frac (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf7bcbce5339c037 : q11EdgeS001G012082P06AtanSeries.hi = N3.frac (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanSeries_exact : atser q11EdgeS001G012082P06AtanRatio = q11EdgeS001G012082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082P06AtanRatio q11EdgeS001G012082P06AtanDown q11EdgeS001G012082P06AtanUp q11EdgeS001G012082P06AtanH0 q11EdgeS001G012082P06AtanP6 q11EdgeS001G012082P06AtanSeries
    q11EdgeS001G012082P06AtanDown_exact q11EdgeS001G012082P06AtanUp_exact q11EdgeS001G012082P06AtanH0_exact q11EdgeS001G012082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P06AtanDown = N3.frac (72224974737) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082P06AtanUp = N3.frac (36112487369) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G012082P06AtanH0 = N3.frac (992739969949745742734215300264845804179633148236964668543039970162842887408857403931221956361437348176453277902558540853757) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_46f7bd2e72e860c1
  have hBridge7 : q11EdgeS001G012082P06AtanP6 = N3.frac (20148781316011742553636143208963200326668382756757289223557781846873163333899688857943572321798782723270641908417793230339661708481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_85ef4feea2455fdf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (72224974737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72224974737 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (72224974737 : Int) * (992739969949745742734215300264845804179633148236964668543039970162842887408857403931221956361437348176453277902558540853757 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (71700619250030525428552001367147357616074453141342549275082640442192561319204861388967910283744528913052611014773130960826181736536909 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanH0) = N3.frac (71700619250030525428552001367147357616074453141342549275082640442192561319204861388967910283744528913052611014773130960826181736536909) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (72224974737 : Int) * (20148781316011742553636143208963200326668382756757289223557781846873163333899688857943572321798782723270641908417793230339661708481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1455245221530285719531718310757481255556294091983441630212063139150171424234179723457134892713449516585574173849248583702571688824166483644497 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanP6) = N3.frac (1455245221530285719531718310757481255556294091983441630212063139150171424234179723457134892713449516585574173849248583702571688824166483644497) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1455245221530285719531718310757481255556294091983441630212063139150171424234179723457134892713449516585574173849248583702571688824166483644497 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1455245221530285719531718310757481255556294091983441630212063139150171424234179723457134892713449516585574173849248583702571688824166483644497 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanP6) / (13 : Rat)) = N3.frac (1455245221530285719531718310757481255556294091983441630212063139150171424234179723457134892713449516585574173849248583702571688824166483644497) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((71700619250030525428552001367147357616074453141342549275082640442192561319204861388967910283744528913052611014773130960826181736536909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1455245221530285719531718310757481255556294091983441630212063139150171424234179723457134892713449516585574173849248583702571688824166483644497 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanH0) - ((q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanP6) / (13 : Rat))) = N3.frac (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((71700619250030525428552001367147357616074453141342549275082640442192561319204861388967910283744528913052611014773130960826181736536909 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1455245221530285719531718310757481255556294091983441630212063139150171424234179723457134892713449516585574173849248583702571688824166483644497 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1126849488618355505405057725879086722945439947854516357710781101021417524172024896423861050885296902919148202762632122735543539608612238245316744575226308381137 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanH0) + ((q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanP6) / (13 : Rat))) = N3.frac (1126849488618355505405057725879086722945439947854516357710781101021417524172024896423861050885296902919148202762632122735543539608612238245316744575226308381137) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36112487369 : Int) * 1099511627776 - (72224974737 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G012082P06AtanUp - q11EdgeS001G012082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1126849488618355505405057725879086722945439947854516357710781101021417524172024896423861050885296902919148202762632122735543539608612238245316744575226308381137 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanH0) + ((q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P06AtanUp - q11EdgeS001G012082P06AtanDown)) = N3.frac (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082P06AtanSeries.lo = N3.frac (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a79d31b434133006
  have hBridge52 : q11EdgeS001G012082P06AtanSeries.hi = N3.frac (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf7bcbce5339c037
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanH0) - ((q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanP6) / (13 : Rat))) = q11EdgeS001G012082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanH0) + ((q11EdgeS001G012082P06AtanDown * q11EdgeS001G012082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P06AtanUp - q11EdgeS001G012082P06AtanDown)) = q11EdgeS001G012082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1bf3790ba69d67b5 : q11EdgeS001G012082P06AtanShifted.lo = N3.frac (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23c4fb349a83f4d3 : q11EdgeS001G012082P06AtanShifted.hi = N3.frac (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanShifted_exact : atanS q11EdgeS001G012082P06AtanReduced = q11EdgeS001G012082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082P06AtanReduced q11EdgeS001G012082P06AtanRatio q11EdgeS001G012082P06AtanIndex q11EdgeS001G012082P06AtanSeries q11EdgeS001G012082P06AtanShifted
    q11EdgeS001G012082P06AtanIndex_exact q11EdgeS001G012082P06AtanRatio_exact q11EdgeS001G012082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P06AtanSeries.lo = N3.frac (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a79d31b434133006
  have hBridge5 : q11EdgeS001G012082P06AtanSeries.hi = N3.frac (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf7bcbce5339c037
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082P06AtanSeries.lo) = N3.frac (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082P06AtanSeries.hi) = N3.frac (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082P06AtanShifted.lo = N3.frac (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bf3790ba69d67b5
  have hBridge17 : q11EdgeS001G012082P06AtanShifted.hi = N3.frac (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23c4fb349a83f4d3
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082P06AtanSeries.lo) = q11EdgeS001G012082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082P06AtanSeries.hi) = q11EdgeS001G012082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f049309a84bf0b62 : q11EdgeS001G012082P06AtanPositive.lo = N3.frac (493204228983807291616522157703720762401172588594397958969336655669842727677809881132056617952617177920956309793833975377635424890503787609659127566176144960814233211793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_76fded19c8f07469 : q11EdgeS001G012082P06AtanPositive.hi = N3.frac (493204228984105323845355316199823156268988085313173602216589555165027596543902379057201742318029935134394032842531621610269586346903458636550163053370146027008287482137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P06AtanPositive_exact : atanP q11EdgeS001G012082P06AtanMagnitude = q11EdgeS001G012082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082P06AtanMagnitude q11EdgeS001G012082P06AtanReduced q11EdgeS001G012082P06AtanShifted q11EdgeS001G012082P06AtanPositive
    q11EdgeS001G012082P06AtanReduced_exact q11EdgeS001G012082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P06AtanMagnitude = N3.frac (2340888353914386120907) (153768816950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (153768816950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153768816949999999999 rfl
  have hInt7 : (1 : Int) * 153768816950000000000 < (2340888353914386120907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2187119536964386120906 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082P06AtanShifted.lo = N3.frac (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1bf3790ba69d67b5
  have hBridge24 : q11EdgeS001G012082P06AtanShifted.hi = N3.frac (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23c4fb349a83f4d3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1126849488633979856899389266997151617080554745214788091414819281631467604754949881976653977813999034964980980078287056525806179756203955363591582443184290712017 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493204228983807291616522157703720762401172588594397958969336655669842727677809881132056617952617177920956309793833975377635424890503787609659127566176144960814233211793999923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P06AtanShifted.hi) = N3.frac (493204228983807291616522157703720762401172588594397958969336655669842727677809881132056617952617177920956309793833975377635424890503787609659127566176144960814233211793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1126849488618354384866237147559082683522340664593949579364330273771362260883407750791864390566909840925280813406504351843429675687202787265116349967033902118447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493204228984105323845355316199823156268988085313173602216589555165027596543902379057201742318029935134394032842531621610269586346903458636550163053370146027008287482137638861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P06AtanShifted.lo) = N3.frac (493204228984105323845355316199823156268988085313173602216589555165027596543902379057201742318029935134394032842531621610269586346903458636550163053370146027008287482137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082P06AtanPositive.lo = N3.frac (493204228983807291616522157703720762401172588594397958969336655669842727677809881132056617952617177920956309793833975377635424890503787609659127566176144960814233211793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f049309a84bf0b62
  have hBridge46 : q11EdgeS001G012082P06AtanPositive.hi = N3.frac (493204228984105323845355316199823156268988085313173602216589555165027596543902379057201742318029935134394032842531621610269586346903458636550163053370146027008287482137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76fded19c8f07469
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (493204228983807291616522157703720762401172588594397958969336655669842727677809881132056617952617177920956309793833975377635424890503787609659127566176144960814233211793999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493204228983807291616522157703720762401172588594397958969336655669842727677809881132056617952617177920956309793833975377635424890503787609659127566176144960814233211793999923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P06AtanShifted.hi) = q11EdgeS001G012082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (493204228984105323845355316199823156268988085313173602216589555165027596543902379057201742318029935134394032842531621610269586346903458636550163053370146027008287482137638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493204228984105323845355316199823156268988085313173602216589555165027596543902379057201742318029935134394032842531621610269586346903458636550163053370146027008287482137638861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P06AtanShifted.lo) = q11EdgeS001G012082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082P06AtanValue_exact : atanI q11EdgeS001G012082P06AtanArgument = q11EdgeS001G012082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082P06AtanArgument q11EdgeS001G012082P06AtanMagnitude q11EdgeS001G012082P06AtanPositive q11EdgeS001G012082P06AtanValue
    q11EdgeS001G012082P06AtanMagnitude_exact q11EdgeS001G012082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P06AtanArgument = N3.frac (2340888353914386120907) (153768816950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (153768816950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153768816949999999999 rfl
  have hInt7 : (0 : Int) * 153768816950000000000 ≤ (2340888353914386120907 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2340888353914386120907 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P06AtanPositive.lo = N3.frac (493204228983807291616522157703720762401172588594397958969336655669842727677809881132056617952617177920956309793833975377635424890503787609659127566176144960814233211793999923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f049309a84bf0b62
  have hBridge10 : q11EdgeS001G012082P06AtanPositive.hi = N3.frac (493204228984105323845355316199823156268988085313173602216589555165027596543902379057201742318029935134394032842531621610269586346903458636550163053370146027008287482137638861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76fded19c8f07469
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1654987465555 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (493204228983807291616522157703720762401172588594397958969336655669842727677809881132056617952617177920956309793833975377635424890503787609659127566176144960814233211793999923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41975479183904208297664614762054501184584326713044416059388506618764332804463630880662225939942897161149561976444451869171548086086849307046179412634925048901416527748661248 rfl
  have hInt13 : (493204228983807291616522157703720762401172588594397958969336655669842727677809881132056617952617177920956309793833975377635424890503787609659127566176144960814233211793999923 : Int) * 1099511627776 < ((1654987465555 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 285690920666499592890655673890388173952301542095866369367888959327658660215644292063153110301880108969654195104724311238851099294156278537592006199061612551098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G012082P06AtanPositive.lo) = N3.frac (1654987465555) 1099511627776 := root129_rdn_cert (1654987465555 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1654987465557 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (493204228984105323845355316199823156268988085313173602216589555165027596543902379057201742318029935134394032842531621610269586346903458636550163053370146027008287482137638861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41998980387555826282291559281709200546692866432631594918554881674807106042573999981786607561316621106968130998656523991950043913711618569265308794242523327319828135344603135 rfl
  have hInt17 : (493204228984105323845355316199823156268988085313173602216589555165027596543902379057201742318029935134394032842531621610269586346903458636550163053370146027008287482137638861 : Int) * 1099511627776 ≤ (1654987465557 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 285667419462847974906028729370733474590193002376279190508722584271615886977533922962028728680506385023835626082512239116072603466531509275372876817454014272680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G012082P06AtanPositive.hi) = N3.frac (1654987465557) 1099511627776 := root129_rup_cert (1654987465557 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082P06AtanValue.lo = N3.frac (1654987465555) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G012082P06AtanValue.hi = N3.frac (1654987465557) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1654987465555 : Int) * 1099511627776 = (1654987465555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082P06AtanPositive.lo) = q11EdgeS001G012082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1654987465557 : Int) * 1099511627776 = (1654987465557 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082P06AtanPositive.hi) = q11EdgeS001G012082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082P06 : EV := ⟨⟨((-864779077121 : Rat) / 1099511627776), ((-432389538559 : Rat) / 549755813888)⟩, ⟨((748186509709 : Rat) / 2199023255552), ((748186509711 : Rat) / 2199023255552)⟩, ⟨((1654987465555 : Rat) / 1099511627776), ((1654987465557 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G012082P06AtU_exact : edge q11EdgeS001G012082P06U q11EdgeS001G012082Y = q11EdgeS001G012082P06 := by
  refine q11Edge082_exact q11EdgeS001G012082P06U q11EdgeS001G012082Y q11EdgeS001G012082P06LogArgument q11EdgeS001G012082P06AtanArgument q11EdgeS001G012082P06LogValue q11EdgeS001G012082P06AtanValue q11EdgeS001G012082P06
    q11EdgeS001G012082P06LogArgument_exact q11EdgeS001G012082P06AtanArgument_exact q11EdgeS001G012082P06LogValue_exact q11EdgeS001G012082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P06U = N3.frac (7022665061743158362721) (5008115926149227645000) := rfl
  have hBridge5 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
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
  have hInt17 : 0 < (5008115926149227645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5008115926149227644999 rfl
  have hInt18 : (0 : Int) * 5008115926149227645000 ≤ (7022665061743158362721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7022665061743158362721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082P06LogValue.lo = N3.frac (748186509709) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G012082P06LogValue.hi = N3.frac (748186509711) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748186509709 : Int) * (2199023255552 : Int) = (748186509709 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.lo) = N3.frac (748186509709) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748186509711 : Int) * (2199023255552 : Int) = (748186509711 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.hi) = N3.frac (748186509711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082P06AtanValue.lo = N3.frac (1654987465555) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G012082P06AtanValue.hi = N3.frac (1654987465557) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748186509709 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450836745843 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1450836745843) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7022665061743158362721 : Int) * (-1450836745843 : Int) * (11012963388102494182878258135040000 : Int) = (-10188740525324774552039147482918803 : Int) * 5008115926149227645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10188740525324774552039147482918803) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (1654987465555 : Int) * (8603877646955073580373639168 : Int) = (1192900615525646367924609375 : Int) * 1001623185229845529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082P06AtanValue.lo) = N3.frac (1192900615525646367924609375) (8603877646955073580373639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10188740525324774552039147482918803 : Int) * 8603877646955073580373639168 + (1192900615525646367924609375 : Int) * 11012963388102494182878258135040000) * (11012963388102494182878258135040000 : Int) = (-8661827737451947201095647482918803 : Int) * 11012963388102494182878258135040000 * 8603877646955073580373639168 := rfl
  have hBridge57 : ((q11EdgeS001G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P06AtanValue.lo)) = N3.frac (-8661827737451947201095647482918803) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748186509711 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450836745841 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1450836745841) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7022665061743158362721 : Int) * (-1450836745841 : Int) * (11012963388102494182878258135040000 : Int) = (-10188740525310729221915661166193361 : Int) * 5008115926149227645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10188740525310729221915661166193361) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (1654987465557 : Int) * (8603877646955073580373639168 : Int) = (1192900615527087950583515625 : Int) * 1001623185229845529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082P06AtanValue.hi) = N3.frac (1192900615527087950583515625) (8603877646955073580373639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10188740525310729221915661166193361 : Int) * 8603877646955073580373639168 + (1192900615527087950583515625 : Int) * 11012963388102494182878258135040000) * (11012963388102494182878258135040000 : Int) = (-8661827737436056645168761166193361 : Int) * 11012963388102494182878258135040000 * 8603877646955073580373639168 := rfl
  have hBridge77 : ((q11EdgeS001G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P06AtanValue.hi)) = N3.frac (-8661827737436056645168761166193361) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11012963388102494182878258135040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-864779077121 : Int) * 11012963388102494182878258135040000 ≤ (-8661827737451947201095647482918803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9538645170248494903171550252367872 rfl
  have hInt80 : (-8661827737451947201095647482918803 : Int) * 1099511627776 < ((-864779077121 : Int)+1) * 11012963388102494182878258135040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1474318217853999279706707882672127 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P06AtanValue.lo))) = N3.frac (-864779077121) 1099511627776 := root129_rdn_cert (-864779077121 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11012963388102494182878258135040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-864779077118 : Int)-1) * 11012963388102494182878258135040000 < (-8661827737436056645168761166193361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4984569407479845083506861475364863 rfl
  have hInt84 : (-8661827737436056645168761166193361 : Int) * 1099511627776 ≤ (-864779077118 : Int) * 11012963388102494182878258135040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6028393980622649099371396659675136 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P06AtanValue.hi))) = N3.frac (-864779077118) 1099511627776 := root129_rup_cert (-864779077118 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082P06.g.lo = N3.frac (-864779077121) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-864779077121 : Int) * 1099511627776 = (-864779077121 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P06AtanValue.lo))) = q11EdgeS001G012082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082P06.g.hi = N3.frac (-432389538559) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-864779077118 : Int) * 549755813888 = (-432389538559 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P06AtanValue.hi))) = q11EdgeS001G012082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082P06.l.lo = N3.frac (748186509709) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748186509709 : Int) * 2199023255552 = (748186509709 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.lo) = q11EdgeS001G012082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082P06.l.hi = N3.frac (748186509711) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748186509711 : Int) * 2199023255552 = (748186509711 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P06LogValue.hi) = q11EdgeS001G012082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082P06.a.lo = N3.frac (1654987465555) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1654987465555 : Int) * 1099511627776 = (1654987465555 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G012082P06AtanValue.lo = q11EdgeS001G012082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082P06.a.hi = N3.frac (1654987465557) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1654987465557 : Int) * 1099511627776 = (1654987465557 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G012082P06AtanValue.hi = q11EdgeS001G012082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082P06_exact : edge (q11EdgeS001G012082X - pinnedEdge 6) q11EdgeS001G012082Y = q11EdgeS001G012082P06 := by
  rw [q11EdgeS001G012082P06U_exact]
  exact q11EdgeS001G012082P06AtU_exact

end Li2Lean.P0.Q11Data
end
