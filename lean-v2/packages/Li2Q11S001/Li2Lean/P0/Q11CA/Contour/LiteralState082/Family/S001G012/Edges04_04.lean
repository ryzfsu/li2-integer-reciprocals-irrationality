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
def q11EdgeS001G012082P04U : Rat := ((8274694043280465273971 : Rat) / 5008115926149227645000)
def q11EdgeS001G012082P04LogArgument : Rat := ((68683365151497037978393554079409628090108841 : Rat) / 25081225129749536167070217430032246025000000)
def q11EdgeS001G012082P04AtanArgument : Rat := ((201821805933669884731 : Rat) / 11251376850000000000)
theorem q11EdgeS001G012082P04U_exact : q11EdgeS001G012082X - pinnedEdge 4 = q11EdgeS001G012082P04U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 32 - (24 : Int) * 5008115926149227645000) * (5008115926149227645000 : Int) = (8274694043280465273971 : Int) * 5008115926149227645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G012082X - pinnedEdge 4) = N3.frac (8274694043280465273971) (5008115926149227645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082P04U = N3.frac (8274694043280465273971) (5008115926149227645000) := rfl
  have hInt9 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8274694043280465273971 : Int) * 5008115926149227645000 = (8274694043280465273971 : Int) * 5008115926149227645000 := rfl
  have hBridge12 : (q11EdgeS001G012082X - pinnedEdge 4) = q11EdgeS001G012082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082P04LogArgument_exact : q11EdgeS001G012082P04U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082P04LogArgument := by
  have hBridge1 : q11EdgeS001G012082P04U = N3.frac (8274694043280465273971) (5008115926149227645000) := rfl
  have hInt2 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8274694043280465273971 : Int) * (8274694043280465273971 : Int) * (25081225129749536167070217430032246025000000 : Int) = (68470561509901214512671054079409628090108841 : Int) * 5008115926149227645000 * 5008115926149227645000 := rfl
  have hBridge6 : (q11EdgeS001G012082P04U * q11EdgeS001G012082P04U) = N3.frac (68470561509901214512671054079409628090108841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04U ^ 2) = (q11EdgeS001G012082P04U * q11EdgeS001G012082P04U) := pow_two q11EdgeS001G012082P04U
  have hBridge8 : (q11EdgeS001G012082P04U ^ 2) = N3.frac (68470561509901214512671054079409628090108841) (25081225129749536167070217430032246025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68470561509901214512671054079409628090108841 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 25081225129749536167070217430032246025000000) * (25081225129749536167070217430032246025000000 : Int) = (68683365151497037978393554079409628090108841 : Int) * 25081225129749536167070217430032246025000000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082P04U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (68683365151497037978393554079409628090108841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082P04LogArgument = N3.frac (68683365151497037978393554079409628090108841) (25081225129749536167070217430032246025000000) := rfl
  have hInt23 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68683365151497037978393554079409628090108841 : Int) * 25081225129749536167070217430032246025000000 = (68683365151497037978393554079409628090108841 : Int) * 25081225129749536167070217430032246025000000 := rfl
  have hBridge26 : ((q11EdgeS001G012082P04U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082P04AtanArgument_exact : q11EdgeS001G012082P04U / q11EdgeS001G012082Y = q11EdgeS001G012082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G012082P04U = N3.frac (8274694043280465273971) (5008115926149227645000) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11251376850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8274694043280465273971 : Int) * 1001623185229845529 * (11251376850000000000 : Int) = (201821805933669884731 : Int) * 5008115926149227645000 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082P04U / q11EdgeS001G012082Y) = N3.frac (201821805933669884731) (11251376850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082P04AtanArgument = N3.frac (201821805933669884731) (11251376850000000000) := rfl
  have hInt10 : (11251376850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11251376850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201821805933669884731 : Int) * 11251376850000000000 = (201821805933669884731 : Int) * 11251376850000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082P04U / q11EdgeS001G012082Y) = q11EdgeS001G012082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082P04LogK : Int := 2
def q11EdgeS001G012082P04LogDown : Rat := ((376367971601 : Rat) / 549755813888)
def q11EdgeS001G012082P04LogUp : Rat := ((752735943203 : Rat) / 1099511627776)
def q11EdgeS001G012082P04LogY : Rat := ((-173387842287 : Rat) / 926123785489)
theorem q11EdgeS001G012082P04LogK_exact : logRed q11EdgeS001G012082P04LogArgument = q11EdgeS001G012082P04LogK := by
  have hBridge1 : q11EdgeS001G012082P04LogArgument = N3.frac (68683365151497037978393554079409628090108841) (25081225129749536167070217430032246025000000) := rfl
  have hInt2 : (25081225129749536167070217430032246025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11522614856995047541009670310817239626892761 : Int) * 68683365151497037978393554079409628090108841 + (-31553959570513164948822510169377772704903085 : Int) * 25081225129749536167070217430032246025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082P04LogArgument.num = (68683365151497037978393554079409628090108841 : Int) ∧ q11EdgeS001G012082P04LogArgument.den = (25081225129749536167070217430032246025000000 : Nat) := N3.canonical hInt2 (11522614856995047541009670310817239626892761) (-31553959570513164948822510169377772704903085) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68683365151497037978393554079409628090108841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68683365151497037978393554079409628090108841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68683365151497037978393554079409628090108841 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (68683365151497037978393554079409628090108841 : Int) * 1 * (50162450259499072334140434860064492050000000 : Int) = (68683365151497037978393554079409628090108841 : Int) * 25081225129749536167070217430032246025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082P04LogArgument / pow2z (1 : Int)) = N3.frac (68683365151497037978393554079409628090108841) (50162450259499072334140434860064492050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50162450259499072334140434860064492050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50162450259499072334140434860064492049999999 rfl
  have hInt41 : (4 : Int) * 50162450259499072334140434860064492050000000 < (68683365151497037978393554079409628090108841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5400294416494824598618922797970916070326522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G012082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G012082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68683365151497037978393554079409628090108841 : Int) - (Nat.log2 25081225129749536167070217430032246025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G012082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G012082P04LogDown_exact : rdn (q11EdgeS001G012082P04LogArgument / pow2z q11EdgeS001G012082P04LogK) = q11EdgeS001G012082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G012082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P04LogArgument = N3.frac (68683365151497037978393554079409628090108841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100324900518998144668280869720128984100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68683365151497037978393554079409628090108841 : Int) * 1 * (100324900518998144668280869720128984100000000 : Int) = (68683365151497037978393554079409628090108841 : Int) * 25081225129749536167070217430032246025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P04LogArgument / pow2z q11EdgeS001G012082P04LogK) = N3.frac (68683365151497037978393554079409628090108841) (100324900518998144668280869720128984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100324900518998144668280869720128984100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752735943202 : Int) * 100324900518998144668280869720128984100000000 ≤ (68683365151497037978393554079409628090108841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41013323899541082763392734830784684718767616 rfl
  have hInt18 : (68683365151497037978393554079409628090108841 : Int) * 1099511627776 < ((752735943202 : Int)+1) * 100324900518998144668280869720128984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59311576619457061904888134889344299381232383 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082P04LogArgument / pow2z q11EdgeS001G012082P04LogK)) = N3.frac (752735943202) 1099511627776 := root129_rdn_cert (752735943202 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P04LogDown = N3.frac (376367971601) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752735943202 : Int) * 549755813888 = (376367971601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082P04LogArgument / pow2z q11EdgeS001G012082P04LogK)) = q11EdgeS001G012082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P04LogUp_exact : rup (q11EdgeS001G012082P04LogArgument / pow2z q11EdgeS001G012082P04LogK) = q11EdgeS001G012082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G012082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P04LogArgument = N3.frac (68683365151497037978393554079409628090108841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100324900518998144668280869720128984100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68683365151497037978393554079409628090108841 : Int) * 1 * (100324900518998144668280869720128984100000000 : Int) = (68683365151497037978393554079409628090108841 : Int) * 25081225129749536167070217430032246025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P04LogArgument / pow2z q11EdgeS001G012082P04LogK) = N3.frac (68683365151497037978393554079409628090108841) (100324900518998144668280869720128984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100324900518998144668280869720128984100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752735943203 : Int)-1) * 100324900518998144668280869720128984100000000 < (68683365151497037978393554079409628090108841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41013323899541082763392734830784684718767615 rfl
  have hInt18 : (68683365151497037978393554079409628090108841 : Int) * 1099511627776 ≤ (752735943203 : Int) * 100324900518998144668280869720128984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59311576619457061904888134889344299381232384 rfl
  have hBridge19 : (rup (q11EdgeS001G012082P04LogArgument / pow2z q11EdgeS001G012082P04LogK)) = N3.frac (752735943203) 1099511627776 := root129_rup_cert (752735943203 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P04LogUp = N3.frac (752735943203) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752735943203 : Int) * 1099511627776 = (752735943203 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082P04LogArgument / pow2z q11EdgeS001G012082P04LogK)) = q11EdgeS001G012082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P04LogY_exact : logCoordinate q11EdgeS001G012082P04LogDown = q11EdgeS001G012082P04LogY := by
  have hBridge1 : q11EdgeS001G012082P04LogDown = N3.frac (376367971601) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((376367971601 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173387842287 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082P04LogDown - (1 : Rat)) = N3.frac (-173387842287) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((376367971601 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926123785489 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082P04LogDown + (1 : Rat)) = N3.frac (926123785489) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-173387842287 : Int) * 549755813888 * (926123785489 : Int) = (-173387842287 : Int) * 549755813888 * (926123785489 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082P04LogDown - (1 : Rat)) / (q11EdgeS001G012082P04LogDown + (1 : Rat))) = N3.frac (-173387842287) (926123785489) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082P04LogDown = ((q11EdgeS001G012082P04LogDown - (1 : Rat)) / (q11EdgeS001G012082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082P04LogDown = N3.frac (-173387842287) (926123785489) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt23 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-173387842287 : Int) * 926123785489 = (-173387842287 : Int) * 926123785489 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082P04LogDown = q11EdgeS001G012082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082P04LogH0 : Rat := ((2348622907032649481597125981420103916264205404130048221873574604201475220574307313867118393532461435589541321385480291516 : Rat) / 2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005)
def q11EdgeS001G012082P04LogH1 : Rat := ((2764338494296958794974273605352537511063861290392754625757602114723960754459758223793001502955557 : Rat) / 8117897531976280017792798346392010901987061708401942230500973200047535233032730400064268621923215)
def q11EdgeS001G012082P04LogH2 : Rat := ((647218426426572315655714325958074342429778990195534630841844246211475936 : Rat) / 3154890089994106596514432290985026255676375584245112567238546826920792805)
def q11EdgeS001G012082P04LogH3 : Rat := ((108041264519295536224877433358261742182296648275 : Rat) / 735658323407285773810902375629110632226407512641)
def q11EdgeS001G012082P04LogH4 : Rat := ((882302547382700220470332 : Rat) / 7719347394436277582722089)
def q11EdgeS001G012082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P04LogP1 : Rat := ((30063343852941585390369 : Rat) / 857705266048475286969121)
def q11EdgeS001G012082P04LogP2 : Rat := ((903804643620200608618252375370132342117956161 : Rat) / 735658323407285773810902375629110632226407512641)
def q11EdgeS001G012082P04LogP3 : Rat := ((27171389777039418238290637279507972920399665593821200184099613613409 : Rat) / 630978017998821319302886458197005251135275116849022513447709365384158561)
def q11EdgeS001G012082P04LogP4 : Rat := ((816862833829437828705853417741059571247583070859362907833567580049988494262431779917857921 : Rat) / 541193168798418667852853223092800726799137447226796148700064880003169015535515360004284574794881)
def q11EdgeS001G012082P04LogP5 : Rat := ((24557628254102673474509566259764687733650790889731947505977995558793448149598526798267001338530039437299063762849 : Rat) / 464184230827865078053328408782766353777917800933734338512500434286190245013912209807534372102535140734628519220755869601)
def q11EdgeS001G012082P04LogP6 : Rat := ((738284422415802206362836697259985991461675722567531519819264150655923220875464324055516788511146374002673200764404674206488397704601281 : Rat) / 398133259197720880779762267432558201858728284094528716611561545580668153226982956966945522215787730481530319987966851554053581956825329989590721)
theorem q11EdgeS001G012082P04LogH6_exact : hsum (q11EdgeS001G012082P04LogY ^ 2) 6 0 = q11EdgeS001G012082P04LogH6 := by
  have hBridge1 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt2 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge6 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge8 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082P04LogH5_exact : hsum (q11EdgeS001G012082P04LogY ^ 2) 5 1 = q11EdgeS001G012082P04LogH5 := by
  have hBridge1 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt2 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge6 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge8 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30063343852941585390369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 857705266048475286969121 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH6)) = q11EdgeS001G012082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P04LogY ^ 2) 5 0 q11EdgeS001G012082P04LogH6 q11EdgeS001G012082P04LogH5 q11EdgeS001G012082P04LogH6_exact hBridge32
theorem q11EdgeS001G012082P04LogH4_exact : hsum (q11EdgeS001G012082P04LogY ^ 2) 4 2 = q11EdgeS001G012082P04LogH4 := by
  have hBridge1 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt2 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge6 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge8 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P04LogH4 = N3.frac (882302547382700220470332) (7719347394436277582722089) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30063343852941585390369 : Int) * (1 : Int) * (857705266048475286969121 : Int) = (2733031259358325944579 : Int) * 857705266048475286969121 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH5) = N3.frac (2733031259358325944579) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7719347394436277582722089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 857705266048475286969121 + (2733031259358325944579 : Int) * 9) * (7719347394436277582722089 : Int) = (882302547382700220470332 : Int) * 9 * 857705266048475286969121 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH5)) = N3.frac (882302547382700220470332) (7719347394436277582722089) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7719347394436277582722089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7719347394436277582722089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (882302547382700220470332 : Int) * 7719347394436277582722089 = (882302547382700220470332 : Int) * 7719347394436277582722089 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH5)) = q11EdgeS001G012082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P04LogY ^ 2) 4 1 q11EdgeS001G012082P04LogH5 q11EdgeS001G012082P04LogH4 q11EdgeS001G012082P04LogH5_exact hBridge32
theorem q11EdgeS001G012082P04LogH3_exact : hsum (q11EdgeS001G012082P04LogY ^ 2) 3 3 = q11EdgeS001G012082P04LogH3 := by
  have hBridge1 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt2 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge6 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge8 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P04LogH3 = N3.frac (108041264519295536224877433358261742182296648275) (735658323407285773810902375629110632226407512641) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P04LogH4 = N3.frac (882302547382700220470332) (7719347394436277582722089) := rfl
  have hInt19 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7719347394436277582722089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (735658323407285773810902375629110632226407512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30063343852941585390369 : Int) * (882302547382700220470332 : Int) * (735658323407285773810902375629110632226407512641 : Int) = (2947218318254711394748522554103080435667003612 : Int) * 857705266048475286969121 * 7719347394436277582722089 := rfl
  have hBridge23 : ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH4) = N3.frac (2947218318254711394748522554103080435667003612) (735658323407285773810902375629110632226407512641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (735658323407285773810902375629110632226407512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (735658323407285773810902375629110632226407512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 735658323407285773810902375629110632226407512641 + (2947218318254711394748522554103080435667003612 : Int) * 7) * (735658323407285773810902375629110632226407512641 : Int) = (108041264519295536224877433358261742182296648275 : Int) * 7 * 735658323407285773810902375629110632226407512641 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH4)) = N3.frac (108041264519295536224877433358261742182296648275) (735658323407285773810902375629110632226407512641) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (735658323407285773810902375629110632226407512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (735658323407285773810902375629110632226407512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108041264519295536224877433358261742182296648275 : Int) * 735658323407285773810902375629110632226407512641 = (108041264519295536224877433358261742182296648275 : Int) * 735658323407285773810902375629110632226407512641 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH4)) = q11EdgeS001G012082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P04LogY ^ 2) 3 2 q11EdgeS001G012082P04LogH4 q11EdgeS001G012082P04LogH3 q11EdgeS001G012082P04LogH4_exact hBridge32
theorem q11EdgeS001G012082P04LogH2_exact : hsum (q11EdgeS001G012082P04LogY ^ 2) 2 4 = q11EdgeS001G012082P04LogH2 := by
  have hBridge1 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt2 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge6 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge8 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P04LogH2 = N3.frac (647218426426572315655714325958074342429778990195534630841844246211475936) (3154890089994106596514432290985026255676375584245112567238546826920792805) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P04LogH3 = N3.frac (108041264519295536224877433358261742182296648275) (735658323407285773810902375629110632226407512641) := rfl
  have hInt19 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (735658323407285773810902375629110632226407512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (630978017998821319302886458197005251135275116849022513447709365384158561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30063343852941585390369 : Int) * (108041264519295536224877433358261742182296648275 : Int) * (630978017998821319302886458197005251135275116849022513447709365384158561 : Int) = (3248081685550199270565573552213818258900774669302423478826976165463475 : Int) * 857705266048475286969121 * 735658323407285773810902375629110632226407512641 := rfl
  have hBridge23 : ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH3) = N3.frac (3248081685550199270565573552213818258900774669302423478826976165463475) (630978017998821319302886458197005251135275116849022513447709365384158561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (630978017998821319302886458197005251135275116849022513447709365384158561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3154890089994106596514432290985026255676375584245112567238546826920792805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 630978017998821319302886458197005251135275116849022513447709365384158561 + (3248081685550199270565573552213818258900774669302423478826976165463475 : Int) * 5) * (3154890089994106596514432290985026255676375584245112567238546826920792805 : Int) = (647218426426572315655714325958074342429778990195534630841844246211475936 : Int) * 5 * 630978017998821319302886458197005251135275116849022513447709365384158561 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH3)) = N3.frac (647218426426572315655714325958074342429778990195534630841844246211475936) (3154890089994106596514432290985026255676375584245112567238546826920792805) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3154890089994106596514432290985026255676375584245112567238546826920792805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3154890089994106596514432290985026255676375584245112567238546826920792805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (647218426426572315655714325958074342429778990195534630841844246211475936 : Int) * 3154890089994106596514432290985026255676375584245112567238546826920792805 = (647218426426572315655714325958074342429778990195534630841844246211475936 : Int) * 3154890089994106596514432290985026255676375584245112567238546826920792805 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH3)) = q11EdgeS001G012082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P04LogY ^ 2) 2 3 q11EdgeS001G012082P04LogH3 q11EdgeS001G012082P04LogH2 q11EdgeS001G012082P04LogH3_exact hBridge32
theorem q11EdgeS001G012082P04LogH1_exact : hsum (q11EdgeS001G012082P04LogY ^ 2) 1 5 = q11EdgeS001G012082P04LogH1 := by
  have hBridge1 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt2 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge6 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge8 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P04LogH1 = N3.frac (2764338494296958794974273605352537511063861290392754625757602114723960754459758223793001502955557) (8117897531976280017792798346392010901987061708401942230500973200047535233032730400064268621923215) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P04LogH2 = N3.frac (647218426426572315655714325958074342429778990195534630841844246211475936) (3154890089994106596514432290985026255676375584245112567238546826920792805) := rfl
  have hInt19 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3154890089994106596514432290985026255676375584245112567238546826920792805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2705965843992093339264266115464003633995687236133980743500324400015845077677576800021422873974405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30063343852941585390369 : Int) * (647218426426572315655714325958074342429778990195534630841844246211475936 : Int) * (2705965843992093339264266115464003633995687236133980743500324400015845077677576800021422873974405 : Int) = (19457550101621818570002496629511292356058018086257960752425904902705225594060474590526209660384 : Int) * 857705266048475286969121 * 3154890089994106596514432290985026255676375584245112567238546826920792805 := rfl
  have hBridge23 : ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH2) = N3.frac (19457550101621818570002496629511292356058018086257960752425904902705225594060474590526209660384) (2705965843992093339264266115464003633995687236133980743500324400015845077677576800021422873974405) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2705965843992093339264266115464003633995687236133980743500324400015845077677576800021422873974405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8117897531976280017792798346392010901987061708401942230500973200047535233032730400064268621923215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2705965843992093339264266115464003633995687236133980743500324400015845077677576800021422873974405 + (19457550101621818570002496629511292356058018086257960752425904902705225594060474590526209660384 : Int) * 3) * (8117897531976280017792798346392010901987061708401942230500973200047535233032730400064268621923215 : Int) = (2764338494296958794974273605352537511063861290392754625757602114723960754459758223793001502955557 : Int) * 3 * 2705965843992093339264266115464003633995687236133980743500324400015845077677576800021422873974405 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH2)) = N3.frac (2764338494296958794974273605352537511063861290392754625757602114723960754459758223793001502955557) (8117897531976280017792798346392010901987061708401942230500973200047535233032730400064268621923215) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8117897531976280017792798346392010901987061708401942230500973200047535233032730400064268621923215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8117897531976280017792798346392010901987061708401942230500973200047535233032730400064268621923215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2764338494296958794974273605352537511063861290392754625757602114723960754459758223793001502955557 : Int) * 8117897531976280017792798346392010901987061708401942230500973200047535233032730400064268621923215 = (2764338494296958794974273605352537511063861290392754625757602114723960754459758223793001502955557 : Int) * 8117897531976280017792798346392010901987061708401942230500973200047535233032730400064268621923215 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH2)) = q11EdgeS001G012082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P04LogY ^ 2) 1 4 q11EdgeS001G012082P04LogH2 q11EdgeS001G012082P04LogH1 q11EdgeS001G012082P04LogH2_exact hBridge32
theorem q11EdgeS001G012082P04LogH0_exact : hsum (q11EdgeS001G012082P04LogY ^ 2) 0 6 = q11EdgeS001G012082P04LogH0 := by
  have hBridge1 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt2 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge6 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge8 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P04LogH0 = N3.frac (2348622907032649481597125981420103916264205404130048221873574604201475220574307313867118393532461435589541321385480291516) (2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P04LogH1 = N3.frac (2764338494296958794974273605352537511063861290392754625757602114723960754459758223793001502955557) (8117897531976280017792798346392010901987061708401942230500973200047535233032730400064268621923215) := rfl
  have hInt19 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8117897531976280017792798346392010901987061708401942230500973200047535233032730400064268621923215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30063343852941585390369 : Int) * (2764338494296958794974273605352537511063861290392754625757602114723960754459758223793001502955557 : Int) * (2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005 : Int) = (27701752893324091330483937506272147374616399461376529311072432770523995504746264829446533019785731916398725281700943511 : Int) * 857705266048475286969121 * 8117897531976280017792798346392010901987061708401942230500973200047535233032730400064268621923215 := rfl
  have hBridge23 : ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH1) = N3.frac (27701752893324091330483937506272147374616399461376529311072432770523995504746264829446533019785731916398725281700943511) (2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005 + (27701752893324091330483937506272147374616399461376529311072432770523995504746264829446533019785731916398725281700943511 : Int) * 1) * (2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005 : Int) = (2348622907032649481597125981420103916264205404130048221873574604201475220574307313867118393532461435589541321385480291516 : Int) * 1 * 2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH1)) = N3.frac (2348622907032649481597125981420103916264205404130048221873574604201475220574307313867118393532461435589541321385480291516) (2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2348622907032649481597125981420103916264205404130048221873574604201475220574307313867118393532461435589541321385480291516 : Int) * 2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005 = (2348622907032649481597125981420103916264205404130048221873574604201475220574307313867118393532461435589541321385480291516 : Int) * 2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P04LogY ^ 2) * q11EdgeS001G012082P04LogH1)) = q11EdgeS001G012082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P04LogY ^ 2) 0 5 q11EdgeS001G012082P04LogH1 q11EdgeS001G012082P04LogH0 q11EdgeS001G012082P04LogH1_exact hBridge32
theorem q11EdgeS001G012082P04LogP0_exact : (q11EdgeS001G012082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P04LogP0 := by
  have hBridge1 : q11EdgeS001G012082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082P04LogP1_exact : (q11EdgeS001G012082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P04LogP1 := by
  have hBridge1 : q11EdgeS001G012082P04LogP1 = N3.frac (30063343852941585390369) (857705266048475286969121) := rfl
  have hBridge2 : q11EdgeS001G012082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt4 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge8 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge10 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30063343852941585390369 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 1 * 857705266048475286969121 := rfl
  have hBridge15 : (q11EdgeS001G012082P04LogP0 * (q11EdgeS001G012082P04LogY ^ 2)) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30063343852941585390369 : Int) * 857705266048475286969121 = (30063343852941585390369 : Int) * 857705266048475286969121 := rfl
  have hBridge19 : (q11EdgeS001G012082P04LogP0 * (q11EdgeS001G012082P04LogY ^ 2)) = q11EdgeS001G012082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P04LogY ^ 2) 0 q11EdgeS001G012082P04LogP0 q11EdgeS001G012082P04LogP1 q11EdgeS001G012082P04LogP0_exact hBridge19
theorem q11EdgeS001G012082P04LogP2_exact : (q11EdgeS001G012082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P04LogP2 := by
  have hBridge1 : q11EdgeS001G012082P04LogP2 = N3.frac (903804643620200608618252375370132342117956161) (735658323407285773810902375629110632226407512641) := rfl
  have hBridge2 : q11EdgeS001G012082P04LogP1 = N3.frac (30063343852941585390369) (857705266048475286969121) := rfl
  have hBridge3 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt4 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge8 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge10 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge9.trans hBridge8
  have hInt11 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (735658323407285773810902375629110632226407512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30063343852941585390369 : Int) * (30063343852941585390369 : Int) * (735658323407285773810902375629110632226407512641 : Int) = (903804643620200608618252375370132342117956161 : Int) * 857705266048475286969121 * 857705266048475286969121 := rfl
  have hBridge15 : (q11EdgeS001G012082P04LogP1 * (q11EdgeS001G012082P04LogY ^ 2)) = N3.frac (903804643620200608618252375370132342117956161) (735658323407285773810902375629110632226407512641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (735658323407285773810902375629110632226407512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (735658323407285773810902375629110632226407512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (903804643620200608618252375370132342117956161 : Int) * 735658323407285773810902375629110632226407512641 = (903804643620200608618252375370132342117956161 : Int) * 735658323407285773810902375629110632226407512641 := rfl
  have hBridge19 : (q11EdgeS001G012082P04LogP1 * (q11EdgeS001G012082P04LogY ^ 2)) = q11EdgeS001G012082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P04LogY ^ 2) 1 q11EdgeS001G012082P04LogP1 q11EdgeS001G012082P04LogP2 q11EdgeS001G012082P04LogP1_exact hBridge19
theorem q11EdgeS001G012082P04LogP3_exact : (q11EdgeS001G012082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P04LogP3 := by
  have hBridge1 : q11EdgeS001G012082P04LogP3 = N3.frac (27171389777039418238290637279507972920399665593821200184099613613409) (630978017998821319302886458197005251135275116849022513447709365384158561) := rfl
  have hBridge2 : q11EdgeS001G012082P04LogP2 = N3.frac (903804643620200608618252375370132342117956161) (735658323407285773810902375629110632226407512641) := rfl
  have hBridge3 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt4 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge8 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge10 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge9.trans hBridge8
  have hInt11 : (735658323407285773810902375629110632226407512641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (630978017998821319302886458197005251135275116849022513447709365384158561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (903804643620200608618252375370132342117956161 : Int) * (30063343852941585390369 : Int) * (630978017998821319302886458197005251135275116849022513447709365384158561 : Int) = (27171389777039418238290637279507972920399665593821200184099613613409 : Int) * 735658323407285773810902375629110632226407512641 * 857705266048475286969121 := rfl
  have hBridge15 : (q11EdgeS001G012082P04LogP2 * (q11EdgeS001G012082P04LogY ^ 2)) = N3.frac (27171389777039418238290637279507972920399665593821200184099613613409) (630978017998821319302886458197005251135275116849022513447709365384158561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (630978017998821319302886458197005251135275116849022513447709365384158561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (630978017998821319302886458197005251135275116849022513447709365384158561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27171389777039418238290637279507972920399665593821200184099613613409 : Int) * 630978017998821319302886458197005251135275116849022513447709365384158561 = (27171389777039418238290637279507972920399665593821200184099613613409 : Int) * 630978017998821319302886458197005251135275116849022513447709365384158561 := rfl
  have hBridge19 : (q11EdgeS001G012082P04LogP2 * (q11EdgeS001G012082P04LogY ^ 2)) = q11EdgeS001G012082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P04LogY ^ 2) 2 q11EdgeS001G012082P04LogP2 q11EdgeS001G012082P04LogP3 q11EdgeS001G012082P04LogP2_exact hBridge19
theorem q11EdgeS001G012082P04LogP4_exact : (q11EdgeS001G012082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P04LogP4 := by
  have hBridge1 : q11EdgeS001G012082P04LogP4 = N3.frac (816862833829437828705853417741059571247583070859362907833567580049988494262431779917857921) (541193168798418667852853223092800726799137447226796148700064880003169015535515360004284574794881) := rfl
  have hBridge2 : q11EdgeS001G012082P04LogP3 = N3.frac (27171389777039418238290637279507972920399665593821200184099613613409) (630978017998821319302886458197005251135275116849022513447709365384158561) := rfl
  have hBridge3 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt4 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge8 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge10 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge9.trans hBridge8
  have hInt11 : (630978017998821319302886458197005251135275116849022513447709365384158561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (541193168798418667852853223092800726799137447226796148700064880003169015535515360004284574794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27171389777039418238290637279507972920399665593821200184099613613409 : Int) * (30063343852941585390369 : Int) * (541193168798418667852853223092800726799137447226796148700064880003169015535515360004284574794881 : Int) = (816862833829437828705853417741059571247583070859362907833567580049988494262431779917857921 : Int) * 630978017998821319302886458197005251135275116849022513447709365384158561 * 857705266048475286969121 := rfl
  have hBridge15 : (q11EdgeS001G012082P04LogP3 * (q11EdgeS001G012082P04LogY ^ 2)) = N3.frac (816862833829437828705853417741059571247583070859362907833567580049988494262431779917857921) (541193168798418667852853223092800726799137447226796148700064880003169015535515360004284574794881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (541193168798418667852853223092800726799137447226796148700064880003169015535515360004284574794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (541193168798418667852853223092800726799137447226796148700064880003169015535515360004284574794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (816862833829437828705853417741059571247583070859362907833567580049988494262431779917857921 : Int) * 541193168798418667852853223092800726799137447226796148700064880003169015535515360004284574794881 = (816862833829437828705853417741059571247583070859362907833567580049988494262431779917857921 : Int) * 541193168798418667852853223092800726799137447226796148700064880003169015535515360004284574794881 := rfl
  have hBridge19 : (q11EdgeS001G012082P04LogP3 * (q11EdgeS001G012082P04LogY ^ 2)) = q11EdgeS001G012082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P04LogY ^ 2) 3 q11EdgeS001G012082P04LogP3 q11EdgeS001G012082P04LogP4 q11EdgeS001G012082P04LogP3_exact hBridge19
theorem q11EdgeS001G012082P04LogP5_exact : (q11EdgeS001G012082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P04LogP5 := by
  have hBridge1 : q11EdgeS001G012082P04LogP5 = N3.frac (24557628254102673474509566259764687733650790889731947505977995558793448149598526798267001338530039437299063762849) (464184230827865078053328408782766353777917800933734338512500434286190245013912209807534372102535140734628519220755869601) := rfl
  have hBridge2 : q11EdgeS001G012082P04LogP4 = N3.frac (816862833829437828705853417741059571247583070859362907833567580049988494262431779917857921) (541193168798418667852853223092800726799137447226796148700064880003169015535515360004284574794881) := rfl
  have hBridge3 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt4 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge8 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge10 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge9.trans hBridge8
  have hInt11 : (541193168798418667852853223092800726799137447226796148700064880003169015535515360004284574794881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (464184230827865078053328408782766353777917800933734338512500434286190245013912209807534372102535140734628519220755869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (816862833829437828705853417741059571247583070859362907833567580049988494262431779917857921 : Int) * (30063343852941585390369 : Int) * (464184230827865078053328408782766353777917800933734338512500434286190245013912209807534372102535140734628519220755869601 : Int) = (24557628254102673474509566259764687733650790889731947505977995558793448149598526798267001338530039437299063762849 : Int) * 541193168798418667852853223092800726799137447226796148700064880003169015535515360004284574794881 * 857705266048475286969121 := rfl
  have hBridge15 : (q11EdgeS001G012082P04LogP4 * (q11EdgeS001G012082P04LogY ^ 2)) = N3.frac (24557628254102673474509566259764687733650790889731947505977995558793448149598526798267001338530039437299063762849) (464184230827865078053328408782766353777917800933734338512500434286190245013912209807534372102535140734628519220755869601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (464184230827865078053328408782766353777917800933734338512500434286190245013912209807534372102535140734628519220755869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (464184230827865078053328408782766353777917800933734338512500434286190245013912209807534372102535140734628519220755869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24557628254102673474509566259764687733650790889731947505977995558793448149598526798267001338530039437299063762849 : Int) * 464184230827865078053328408782766353777917800933734338512500434286190245013912209807534372102535140734628519220755869601 = (24557628254102673474509566259764687733650790889731947505977995558793448149598526798267001338530039437299063762849 : Int) * 464184230827865078053328408782766353777917800933734338512500434286190245013912209807534372102535140734628519220755869601 := rfl
  have hBridge19 : (q11EdgeS001G012082P04LogP4 * (q11EdgeS001G012082P04LogY ^ 2)) = q11EdgeS001G012082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P04LogY ^ 2) 4 q11EdgeS001G012082P04LogP4 q11EdgeS001G012082P04LogP5 q11EdgeS001G012082P04LogP4_exact hBridge19
theorem q11EdgeS001G012082P04LogP6_exact : (q11EdgeS001G012082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P04LogP6 := by
  have hBridge1 : q11EdgeS001G012082P04LogP6 = N3.frac (738284422415802206362836697259985991461675722567531519819264150655923220875464324055516788511146374002673200764404674206488397704601281) (398133259197720880779762267432558201858728284094528716611561545580668153226982956966945522215787730481530319987966851554053581956825329989590721) := rfl
  have hBridge2 : q11EdgeS001G012082P04LogP5 = N3.frac (24557628254102673474509566259764687733650790889731947505977995558793448149598526798267001338530039437299063762849) (464184230827865078053328408782766353777917800933734338512500434286190245013912209807534372102535140734628519220755869601) := rfl
  have hBridge3 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hInt4 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge8 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge10 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge9.trans hBridge8
  have hInt11 : (464184230827865078053328408782766353777917800933734338512500434286190245013912209807534372102535140734628519220755869601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (398133259197720880779762267432558201858728284094528716611561545580668153226982956966945522215787730481530319987966851554053581956825329989590721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24557628254102673474509566259764687733650790889731947505977995558793448149598526798267001338530039437299063762849 : Int) * (30063343852941585390369 : Int) * (398133259197720880779762267432558201858728284094528716611561545580668153226982956966945522215787730481530319987966851554053581956825329989590721 : Int) = (738284422415802206362836697259985991461675722567531519819264150655923220875464324055516788511146374002673200764404674206488397704601281 : Int) * 464184230827865078053328408782766353777917800933734338512500434286190245013912209807534372102535140734628519220755869601 * 857705266048475286969121 := rfl
  have hBridge15 : (q11EdgeS001G012082P04LogP5 * (q11EdgeS001G012082P04LogY ^ 2)) = N3.frac (738284422415802206362836697259985991461675722567531519819264150655923220875464324055516788511146374002673200764404674206488397704601281) (398133259197720880779762267432558201858728284094528716611561545580668153226982956966945522215787730481530319987966851554053581956825329989590721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (398133259197720880779762267432558201858728284094528716611561545580668153226982956966945522215787730481530319987966851554053581956825329989590721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (398133259197720880779762267432558201858728284094528716611561545580668153226982956966945522215787730481530319987966851554053581956825329989590721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (738284422415802206362836697259985991461675722567531519819264150655923220875464324055516788511146374002673200764404674206488397704601281 : Int) * 398133259197720880779762267432558201858728284094528716611561545580668153226982956966945522215787730481530319987966851554053581956825329989590721 = (738284422415802206362836697259985991461675722567531519819264150655923220875464324055516788511146374002673200764404674206488397704601281 : Int) * 398133259197720880779762267432558201858728284094528716611561545580668153226982956966945522215787730481530319987966851554053581956825329989590721 := rfl
  have hBridge19 : (q11EdgeS001G012082P04LogP5 * (q11EdgeS001G012082P04LogY ^ 2)) = q11EdgeS001G012082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P04LogY ^ 2) 5 q11EdgeS001G012082P04LogP5 q11EdgeS001G012082P04LogP6 q11EdgeS001G012082P04LogP5_exact hBridge19
def q11EdgeS001G012082P04LogPositive : QI := ⟨((1107634235033 : Rat) / 1099511627776), ((553817118309 : Rat) / 549755813888)⟩
theorem q11EdgeS001G012082P04LogPositive_exact : logPos q11EdgeS001G012082P04LogArgument q11EdgeS001G012082P04LogK = q11EdgeS001G012082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082P04LogArgument q11EdgeS001G012082P04LogK q11EdgeS001G012082P04LogDown q11EdgeS001G012082P04LogUp q11EdgeS001G012082P04LogY q11EdgeS001G012082P04LogH0 q11EdgeS001G012082P04LogP6 q11EdgeS001G012082P04LogPositive
    q11EdgeS001G012082P04LogDown_exact q11EdgeS001G012082P04LogUp_exact q11EdgeS001G012082P04LogY_exact q11EdgeS001G012082P04LogH0_exact q11EdgeS001G012082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P04LogDown = N3.frac (376367971601) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G012082P04LogUp = N3.frac (752735943203) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P04LogY = N3.frac (-173387842287) (926123785489) := rfl
  have hBridge7 : q11EdgeS001G012082P04LogH0 = N3.frac (2348622907032649481597125981420103916264205404130048221873574604201475220574307313867118393532461435589541321385480291516) (2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005) := rfl
  have hBridge8 : q11EdgeS001G012082P04LogP6 = N3.frac (738284422415802206362836697259985991461675722567531519819264150655923220875464324055516788511146374002673200764404674206488397704601281) (398133259197720880779762267432558201858728284094528716611561545580668153226982956966945522215787730481530319987966851554053581956825329989590721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (376367971601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 376367971600 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926123785489 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926123785488 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-173387842287 : Int) * 1 < (0 : Int) * 926123785489 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173387842286 rfl
  have hBridge16 : q11EdgeS001G012082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G012082P04LogY) = N3.frac (173387842287) (926123785489) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-173387842287) (926123785489))
  have hInt18 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-173387842287 : Int) * (2348622907032649481597125981420103916264205404130048221873574604201475220574307313867118393532461435589541321385480291516 : Int) * (2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445 : Int) = (-407222658196212491474914788538939070124369100834673899531920137126213833117676534101062532092963224208908999499055237117122992137092 : Int) * 926123785489 * 2320921154139325390266642043913831768889589004668671692562502171430951225069561049037671860512675703673142596103779348005 := rfl
  have hBridge22 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogH0) = N3.frac (-407222658196212491474914788538939070124369100834673899531920137126213833117676534101062532092963224208908999499055237117122992137092) (2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-407222658196212491474914788538939070124369100834673899531920137126213833117676534101062532092963224208908999499055237117122992137092 : Int) * (2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445 : Int) = (-814445316392424982949829577077878140248738201669347799063840274252427666235353068202125064185926448417817998998110474234245984274184 : Int) * 1 * 2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogH0)) = N3.frac (-814445316392424982949829577077878140248738201669347799063840274252427666235353068202125064185926448417817998998110474234245984274184) (2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (398133259197720880779762267432558201858728284094528716611561545580668153226982956966945522215787730481530319987966851554053581956825329989590721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (368720681137266489228972693216126782912720434461098363741716295776672008684480147164714372880123280073634932744985341489889025824594982770721355498308847569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173387842287 : Int) * (738284422415802206362836697259985991461675722567531519819264150655923220875464324055516788511146374002673200764404674206488397704601281 : Int) * (368720681137266489228972693216126782912720434461098363741716295776672008684480147164714372880123280073634932744985341489889025824594982770721355498308847569 : Int) = (128009542996780000493426157162450416123386358789275921865323987298322223023536074287233005158651381037147417850540085494760227173300739724246169647 : Int) * 926123785489 * 398133259197720880779762267432558201858728284094528716611561545580668153226982956966945522215787730481530319987966851554053581956825329989590721 := rfl
  have hBridge32 : ((-q11EdgeS001G012082P04LogY) * q11EdgeS001G012082P04LogP6) = N3.frac (128009542996780000493426157162450416123386358789275921865323987298322223023536074287233005158651381037147417850540085494760227173300739724246169647) (368720681137266489228972693216126782912720434461098363741716295776672008684480147164714372880123280073634932744985341489889025824594982770721355498308847569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926123785489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-173387842287 : Int) * (-173387842287 : Int) * (857705266048475286969121 : Int) = (30063343852941585390369 : Int) * 926123785489 * 926123785489 := rfl
  have hBridge37 : (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) = N3.frac (30063343852941585390369) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G012082P04LogY ^ 2) = (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogY) := pow_two q11EdgeS001G012082P04LogY
  have hBridge39 : (q11EdgeS001G012082P04LogY ^ 2) = N3.frac (30063343852941585390369) (857705266048475286969121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 857705266048475286969121 - (30063343852941585390369 : Int) * 1) * (857705266048475286969121 : Int) = (827641922195533701578752 : Int) * 1 * 857705266048475286969121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G012082P04LogY ^ 2)) = N3.frac (827641922195533701578752) (857705266048475286969121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (368720681137266489228972693216126782912720434461098363741716295776672008684480147164714372880123280073634932744985341489889025824594982770721355498308847569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (857705266048475286969121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (355796688407467881898084047246279733226028640312590521117276677939377178463954407755224969996593574806181910014079450619237483261788592891814111054059798528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (827641922195533701578752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (128009542996780000493426157162450416123386358789275921865323987298322223023536074287233005158651381037147417850540085494760227173300739724246169647 : Int) * 857705266048475286969121 * (355796688407467881898084047246279733226028640312590521117276677939377178463954407755224969996593574806181910014079450619237483261788592891814111054059798528 : Int) = (128009542996780000493426157162450416123386358789275921865323987298322223023536074287233005158651381037147417850540085494760227173300739724246169647 : Int) * 368720681137266489228972693216126782912720434461098363741716295776672008684480147164714372880123280073634932744985341489889025824594982770721355498308847569 * (827641922195533701578752 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G012082P04LogY) * q11EdgeS001G012082P04LogP6) / ((1 : Rat) - (q11EdgeS001G012082P04LogY ^ 2))) = N3.frac (128009542996780000493426157162450416123386358789275921865323987298322223023536074287233005158651381037147417850540085494760227173300739724246169647) (355796688407467881898084047246279733226028640312590521117276677939377178463954407755224969996593574806181910014079450619237483261788592891814111054059798528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (355796688407467881898084047246279733226028640312590521117276677939377178463954407755224969996593574806181910014079450619237483261788592891814111054059798528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (177898344203733940949042023623139866613014320156295260558638338969688589231977203877612484998296787403090955007039725309618741630894296445907055527029899264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (128009542996780000493426157162450416123386358789275921865323987298322223023536074287233005158651381037147417850540085494760227173300739724246169647 : Int) * (177898344203733940949042023623139866613014320156295260558638338969688589231977203877612484998296787403090955007039725309618741630894296445907055527029899264 : Int) = (128009542996780000493426157162450416123386358789275921865323987298322223023536074287233005158651381037147417850540085494760227173300739724246169647 : Int) * 1 * 355796688407467881898084047246279733226028640312590521117276677939377178463954407755224969996593574806181910014079450619237483261788592891814111054059798528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G012082P04LogY) * q11EdgeS001G012082P04LogP6) / ((1 : Rat) - (q11EdgeS001G012082P04LogY ^ 2)))) = N3.frac (128009542996780000493426157162450416123386358789275921865323987298322223023536074287233005158651381037147417850540085494760227173300739724246169647) (177898344203733940949042023623139866613014320156295260558638338969688589231977203877612484998296787403090955007039725309618741630894296445907055527029899264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G012082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G012082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G012082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G012082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((752735943203 : Int) * 549755813888 - (376367971601 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G012082P04LogUp - q11EdgeS001G012082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752735943202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (376367971601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (752735943202 : Int) = (1 : Int) * 1099511627776 * (376367971601 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G012082P04LogUp - q11EdgeS001G012082P04LogDown) / q11EdgeS001G012082P04LogDown) = N3.frac (1) (752735943202) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (177898344203733940949042023623139866613014320156295260558638338969688589231977203877612484998296787403090955007039725309618741630894296445907055527029899264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-814445316392424982949829577077878140248738201669347799063840274252427666235353068202125064185926448417817998998110474234245984274184 : Int) * 177898344203733940949042023623139866613014320156295260558638338969688589231977203877612484998296787403090955007039725309618741630894296445907055527029899264 - (128009542996780000493426157162450416123386358789275921865323987298322223023536074287233005158651381037147417850540085494760227173300739724246169647 : Int) * 2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445) * (889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320 : Int) = (-337034544231135828272451433356617298779618724960557589687077734518110810666726112084348477317926785749461796914559628666093757591555691954096362704049117419 : Int) * 2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445 * 177898344203733940949042023623139866613014320156295260558638338969688589231977203877612484998296787403090955007039725309618741630894296445907055527029899264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P04LogY) * q11EdgeS001G012082P04LogP6) / ((1 : Rat) - (q11EdgeS001G012082P04LogY ^ 2))))) = N3.frac (-337034544231135828272451433356617298779618724960557589687077734518110810666726112084348477317926785749461796914559628666093757591555691954096362704049117419) (889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G012082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (84828540899149866556664478122301038080699119642398481635398072705120367637623407305532686709545510961099126342315542845544215026328228209451225055232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-337034544231135828272451433356617298779618724960557589687077734518110810666726112084348477317926785749461796914559628666093757591555691954096362704049117419 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320) * (84828540899149866556664478122301038080699119642398481635398072705120367637623407305532686709545510961099126342315542845544215026328228209451225055232000000000000000000000 : Int) = (85455209053027426912118558017413324315853148299779769357534661597089816116554221692324639504918345955047039409257255156839720038559499428718707885821558302814323873892613 : Int) * 889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P04LogY) * q11EdgeS001G012082P04LogP6) / ((1 : Rat) - (q11EdgeS001G012082P04LogY ^ 2))))) + ((q11EdgeS001G012082P04LogK : Rat) * L2.lo)) = N3.frac (85455209053027426912118558017413324315853148299779769357534661597089816116554221692324639504918345955047039409257255156839720038559499428718707885821558302814323873892613) (84828540899149866556664478122301038080699119642398481635398072705120367637623407305532686709545510961099126342315542845544215026328228209451225055232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (177898344203733940949042023623139866613014320156295260558638338969688589231977203877612484998296787403090955007039725309618741630894296445907055527029899264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-814445316392424982949829577077878140248738201669347799063840274252427666235353068202125064185926448417817998998110474234245984274184 : Int) * 177898344203733940949042023623139866613014320156295260558638338969688589231977203877612484998296787403090955007039725309618741630894296445907055527029899264 + (128009542996780000493426157162450416123386358789275921865323987298322223023536074287233005158651381037147417850540085494760227173300739724246169647 : Int) * 2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445) * (889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320 : Int) = (-337034542951040398304651428422355727155114563726694001794318515864870937683503881848987734445596734162947986543085450160692902643953420221088965461587420949 : Int) * 2149460285093010892154474804790002051131135151085141922121321317739414976541543916082354624025412802954007643044525112073970900099445 * 177898344203733940949042023623139866613014320156295260558638338969688589231977203877612484998296787403090955007039725309618741630894296445907055527029899264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P04LogY) * q11EdgeS001G012082P04LogP6) / ((1 : Rat) - (q11EdgeS001G012082P04LogY ^ 2))))) = N3.frac (-337034542951040398304651428422355727155114563726694001794318515864870937683503881848987734445596734162947986543085450160692902643953420221088965461587420949) (889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752735943202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-337034542951040398304651428422355727155114563726694001794318515864870937683503881848987734445596734162947986543085450160692902643953420221088965461587420949 : Int) * 752735943202 + (1 : Int) * 889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320) * (889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320 : Int) = (-337034542949858720016200187705558894864986046228149215198316377821091141970992085116262161542566784524181455488802294318259587158742739933244767135475328789 : Int) * 889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320 * 752735943202 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P04LogY) * q11EdgeS001G012082P04LogP6) / ((1 : Rat) - (q11EdgeS001G012082P04LogY ^ 2))))) + ((q11EdgeS001G012082P04LogUp - q11EdgeS001G012082P04LogDown) / q11EdgeS001G012082P04LogDown)) = N3.frac (-337034542949858720016200187705558894864986046228149215198316377821091141970992085116262161542566784524181455488802294318259587158742739933244767135475328789) (889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G012082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (84828540899149866556664478122301038080699119642398481635398072705120367637623407305532686709545510961099126342315542845544215026328228209451225055232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-337034542949858720016200187705558894864986046228149215198316377821091141970992085116262161542566784524181455488802294318259587158742739933244767135475328789 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320) * (84828540899149866556664478122301038080699119642398481635398072705120367637623407305532686709545510961099126342315542845544215026328228209451225055232000000000000000000000 : Int) = (85455209175219533946613933564163940706474629143194054364524283703506768373836517907170602188374745230259943984198919110798715856018925285685468805858134725930919195096827 : Int) * 889491721018669704745210118115699333065071600781476302793191694848442946159886019388062424991483937015454775035198626548093708154471482229535277635149496320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P04LogY) * q11EdgeS001G012082P04LogP6) / ((1 : Rat) - (q11EdgeS001G012082P04LogY ^ 2))))) + ((q11EdgeS001G012082P04LogUp - q11EdgeS001G012082P04LogDown) / q11EdgeS001G012082P04LogDown)) + ((q11EdgeS001G012082P04LogK : Rat) * L2.hi)) = N3.frac (85455209175219533946613933564163940706474629143194054364524283703506768373836517907170602188374745230259943984198919110798715856018925285685468805858134725930919195096827) (84828540899149866556664478122301038080699119642398481635398072705120367637623407305532686709545510961099126342315542845544215026328228209451225055232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (84828540899149866556664478122301038080699119642398481635398072705120367637623407305532686709545510961099126342315542845544215026328228209451225055232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1107634235033 : Int) * 84828540899149866556664478122301038080699119642398481635398072705120367637623407305532686709545510961099126342315542845544215026328228209451225055232000000000000000000000 ≤ (85455209053027426912118558017413324315853148299779769357534661597089816116554221692324639504918345955047039409257255156839720038559499428718707885821558302814323873892613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37141221401256053384945039258124742320594309031938427779024192298319132093952675380477426503128196466770463004108076263149695548489624786489626257609164472525069052018688 rfl
  have hInt115 : (85455209053027426912118558017413324315853148299779769357534661597089816116554221692324639504918345955047039409257255156839720038559499428718707885821558302814323873892613 : Int) * 1099511627776 < ((1107634235033 : Int)+1) * 84828540899149866556664478122301038080699119642398481635398072705120367637623407305532686709545510961099126342315542845544215026328228209451225055232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47687319497893813171719438864176295760104810610460053856373880406801235543670731925055260206417314494328663338207466582394519477838603422961598797622835527474930947981311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P04LogY) * q11EdgeS001G012082P04LogP6) / ((1 : Rat) - (q11EdgeS001G012082P04LogY ^ 2))))) + ((q11EdgeS001G012082P04LogK : Rat) * L2.lo))) = N3.frac (1107634235033) 1099511627776 := root129_rdn_cert (1107634235033 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (84828540899149866556664478122301038080699119642398481635398072705120367637623407305532686709545510961099126342315542845544215026328228209451225055232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1107634236618 : Int)-1) * 84828540899149866556664478122301038080699119642398481635398072705120367637623407305532686709545510961099126342315542845544215026328228209451225055232000000000000000000000 < (85455209175219533946613933564163940706474629143194054364524283703506768373836517907170602188374745230259943984198919110798715856018925285685468805858134725930919195096827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20374944025097977780607908716850684907230673039094457074094098752991855230763350605600271596166152240820651035728019734302178672483190131388655209272601128835972702666751 rfl
  have hInt119 : (85455209175219533946613933564163940706474629143194054364524283703506768373836517907170602188374745230259943984198919110798715856018925285685468805858134725930919195096827 : Int) * 1099511627776 ≤ (1107634236618 : Int) * 84828540899149866556664478122301038080699119642398481635398072705120367637623407305532686709545510961099126342315542845544215026328228209451225055232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64453596874051888776056569405450353173468446603304024561303973952128512406860056699932415113379358720278475306587523111242036353845038078062569845959398871164027297333248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P04LogY) * q11EdgeS001G012082P04LogP6) / ((1 : Rat) - (q11EdgeS001G012082P04LogY ^ 2))))) + ((q11EdgeS001G012082P04LogUp - q11EdgeS001G012082P04LogDown) / q11EdgeS001G012082P04LogDown)) + ((q11EdgeS001G012082P04LogK : Rat) * L2.hi))) = N3.frac (1107634236618) 1099511627776 := root129_rup_cert (1107634236618 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G012082P04LogPositive.lo = N3.frac (1107634235033) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G012082P04LogPositive.hi = N3.frac (553817118309) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1107634235033 : Int) * 1099511627776 = (1107634235033 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P04LogY) * q11EdgeS001G012082P04LogP6) / ((1 : Rat) - (q11EdgeS001G012082P04LogY ^ 2))))) + ((q11EdgeS001G012082P04LogK : Rat) * L2.lo))) = q11EdgeS001G012082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1107634236618 : Int) * 549755813888 = (553817118309 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G012082P04LogY * q11EdgeS001G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P04LogY) * q11EdgeS001G012082P04LogP6) / ((1 : Rat) - (q11EdgeS001G012082P04LogY ^ 2))))) + ((q11EdgeS001G012082P04LogUp - q11EdgeS001G012082P04LogDown) / q11EdgeS001G012082P04LogDown)) + ((q11EdgeS001G012082P04LogK : Rat) * L2.hi))) = q11EdgeS001G012082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G012082P04LogValue : QI := ⟨((1107634235033 : Rat) / 1099511627776), ((553817118309 : Rat) / 549755813888)⟩
theorem q11EdgeS001G012082P04LogValue_exact : logI q11EdgeS001G012082P04LogArgument = q11EdgeS001G012082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082P04LogArgument q11EdgeS001G012082P04LogK q11EdgeS001G012082P04LogPositive q11EdgeS001G012082P04LogValue q11EdgeS001G012082P04LogK_exact q11EdgeS001G012082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P04LogArgument = N3.frac (68683365151497037978393554079409628090108841) (25081225129749536167070217430032246025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt7 : (0 : Int) * 25081225129749536167070217430032246025000000 < (68683365151497037978393554079409628090108841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68683365151497037978393554079409628090108840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P04LogPositive.lo = N3.frac (1107634235033) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G012082P04LogPositive.hi = N3.frac (553817118309) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G012082P04LogValue.lo = N3.frac (1107634235033) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G012082P04LogValue.hi = N3.frac (553817118309) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1107634235033 : Int) * 1099511627776 = (1107634235033 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G012082P04LogPositive.lo = q11EdgeS001G012082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (553817118309 : Int) * 549755813888 = (553817118309 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G012082P04LogPositive.hi = q11EdgeS001G012082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082P04AtanMagnitude : Rat := ((201821805933669884731 : Rat) / 11251376850000000000)
def q11EdgeS001G012082P04AtanReduced : Rat := ((11251376850000000000 : Rat) / 201821805933669884731)
def q11EdgeS001G012082P04AtanRatio : Rat := ((11251376850000000000 : Rat) / 201821805933669884731)
def q11EdgeS001G012082P04AtanDown : Rat := ((30648372255 : Rat) / 549755813888)
def q11EdgeS001G012082P04AtanUp : Rat := ((61296744511 : Rat) / 1099511627776)
def q11EdgeS001G012082P04AtanIndex : Nat := 0
theorem q11EdgeS001G012082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082P04AtanArgument = q11EdgeS001G012082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082P04AtanArgument = N3.frac (201821805933669884731) (11251376850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11251376850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11251376849999999999 rfl
  have hInt5 : (0 : Int) * 11251376850000000000 ≤ (201821805933669884731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201821805933669884731 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082P04AtanMagnitude = N3.frac (201821805933669884731) (11251376850000000000) := rfl
  have hInt8 : (11251376850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11251376850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (201821805933669884731 : Int) * 11251376850000000000 = (201821805933669884731 : Int) * 11251376850000000000 := rfl
  have hBridge11 : q11EdgeS001G012082P04AtanArgument = q11EdgeS001G012082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082P04AtanMagnitude = q11EdgeS001G012082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G012082P04AtanMagnitude = N3.frac (201821805933669884731) (11251376850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (11251376850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11251376849999999999 rfl
  have hInt5 : (1 : Int) * 11251376850000000000 < (201821805933669884731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190570429083669884730 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (11251376850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (201821805933669884731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (201821805933669884731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 11251376850000000000 * (201821805933669884731 : Int) = (11251376850000000000 : Int) * 1 * (201821805933669884731 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082P04AtanMagnitude) = N3.frac (11251376850000000000) (201821805933669884731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082P04AtanReduced = N3.frac (11251376850000000000) (201821805933669884731) := rfl
  have hInt14 : (201821805933669884731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (201821805933669884731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11251376850000000000 : Int) * 201821805933669884731 = (11251376850000000000 : Int) * 201821805933669884731 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082P04AtanMagnitude) = q11EdgeS001G012082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082P04AtanIndex_exact : atIdx q11EdgeS001G012082P04AtanReduced = q11EdgeS001G012082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G012082P04AtanReduced = N3.frac (11251376850000000000) (201821805933669884731) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (201821805933669884731 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201821805933669884730 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11251376850000000000 : Int) * 8 < (1 : Int) * 201821805933669884731 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111810791133669884730 rfl
  have hBridge13 : q11EdgeS001G012082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082P04AtanIndex]
theorem q11EdgeS001G012082P04AtanRatio_exact : (q11EdgeS001G012082P04AtanReduced - (q11EdgeS001G012082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082P04AtanReduced * ((q11EdgeS001G012082P04AtanIndex : Rat) / 4)) = q11EdgeS001G012082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G012082P04AtanReduced = N3.frac (11251376850000000000) (201821805933669884731) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (201821805933669884731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (201821805933669884731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11251376850000000000 : Int) * 1 - (0 : Int) * 201821805933669884731) * (201821805933669884731 : Int) = (11251376850000000000 : Int) * 201821805933669884731 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082P04AtanReduced - ((q11EdgeS001G012082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (11251376850000000000) (201821805933669884731) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (201821805933669884731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11251376850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 201821805933669884731 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082P04AtanReduced * ((q11EdgeS001G012082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082P04AtanReduced * ((q11EdgeS001G012082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (201821805933669884731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (201821805933669884731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11251376850000000000 : Int) * 1 * (201821805933669884731 : Int) = (11251376850000000000 : Int) * 201821805933669884731 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P04AtanReduced - ((q11EdgeS001G012082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P04AtanReduced * ((q11EdgeS001G012082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11251376850000000000) (201821805933669884731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082P04AtanRatio = N3.frac (11251376850000000000) (201821805933669884731) := rfl
  have hInt35 : (201821805933669884731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (201821805933669884731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11251376850000000000 : Int) * 201821805933669884731 = (11251376850000000000 : Int) * 201821805933669884731 := rfl
  have hBridge38 : ((q11EdgeS001G012082P04AtanReduced - ((q11EdgeS001G012082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P04AtanReduced * ((q11EdgeS001G012082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082P04AtanDown_exact : rdn q11EdgeS001G012082P04AtanRatio = q11EdgeS001G012082P04AtanDown := by
  have hBridge1 : q11EdgeS001G012082P04AtanRatio = N3.frac (11251376850000000000) (201821805933669884731) := rfl
  have hInt2 : 0 < (201821805933669884731 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61296744510 : Int) * 201821805933669884731 ≤ (11251376850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201738454562742923190 rfl
  have hInt4 : (11251376850000000000 : Int) * 1099511627776 < ((61296744510 : Int)+1) * 201821805933669884731 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83351370926961540 rfl
  have hBridge5 : (rdn q11EdgeS001G012082P04AtanRatio) = N3.frac (61296744510) 1099511627776 := root129_rdn_cert (61296744510 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61296744510 : Int) * 549755813888 = (30648372255 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082P04AtanRatio) = q11EdgeS001G012082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082P04AtanUp_exact : rup q11EdgeS001G012082P04AtanRatio = q11EdgeS001G012082P04AtanUp := by
  have hBridge1 : q11EdgeS001G012082P04AtanRatio = N3.frac (11251376850000000000) (201821805933669884731) := rfl
  have hInt2 : 0 < (201821805933669884731 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61296744511 : Int)-1) * 201821805933669884731 < (11251376850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201738454562742923189 rfl
  have hInt4 : (11251376850000000000 : Int) * 1099511627776 ≤ (61296744511 : Int) * 201821805933669884731 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83351370926961541 rfl
  have hBridge5 : (rup q11EdgeS001G012082P04AtanRatio) = N3.frac (61296744511) 1099511627776 := root129_rup_cert (61296744511 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P04AtanUp = N3.frac (61296744511) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61296744511 : Int) * 1099511627776 = (61296744511 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082P04AtanRatio) = q11EdgeS001G012082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082P04AtanH0 : Rat := ((193972300213604252062456122070658570202450689832706845326373257120557226353641714920475726668958894483095726817711449273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS001G012082P04AtanH1 : Rat := ((641269451543727333581081162838510259666334675331789190861402534287521791858656106517296852318997 : Rat) / (231 * 2 ^ 312))
def q11EdgeS001G012082P04AtanH2 : Rat := ((2121030178646587390609854574362320420803853921686629340293149167021899293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G012082P04AtanH3 : Rat := ((1002359690709662270113244681513432217068842996871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G012082P04AtanH4 : Rat := ((3316092099443300746376759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G012082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P04AtanP1 : Rat := ((939322721881053785025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G012082P04AtanP2 : Rat := ((882327175842031519170319878156878914250625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G012082P04AtanP3 : Rat := ((828789964401560210660869141841069142891537739091750567721890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G012082P04AtanP4 : Rat := ((778501245229375208850030443157283130925314602295173109995238816583954951705312890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G012082P04AtanP5 : Rat := ((731263908656646459062970628872554221038368173906265911787824843087366309257353345462307391312080087890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G012082P04AtanP6 : Rat := ((686892805092739441236158907336342780514363883298829660579698627425018805049195427247963443579087163912882987832594824462890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G012082P04AtanH6_exact : hsum (-q11EdgeS001G012082P04AtanDown ^ 2) 6 0 = q11EdgeS001G012082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30648372255 : Int) * (30648372255 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04AtanDown ^ 2) = (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) := pow_two q11EdgeS001G012082P04AtanDown
  have hBridge8 : (q11EdgeS001G012082P04AtanDown ^ 2) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P04AtanDown ^ 2)) = N3.frac (-939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082P04AtanH5_exact : hsum (-q11EdgeS001G012082P04AtanDown ^ 2) 5 1 = q11EdgeS001G012082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30648372255 : Int) * (30648372255 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04AtanDown ^ 2) = (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) := pow_two q11EdgeS001G012082P04AtanDown
  have hBridge8 : (q11EdgeS001G012082P04AtanDown ^ 2) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P04AtanDown ^ 2)) = N3.frac (-939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-939322721881053785025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH6)) = q11EdgeS001G012082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P04AtanDown ^ 2) 5 0 q11EdgeS001G012082P04AtanH6 q11EdgeS001G012082P04AtanH5 q11EdgeS001G012082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bd9df6389b7afbb4 : q11EdgeS001G012082P04AtanH4 = N3.frac (3316092099443300746376759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanH4_exact : hsum (-q11EdgeS001G012082P04AtanDown ^ 2) 4 2 = q11EdgeS001G012082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30648372255 : Int) * (30648372255 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04AtanDown ^ 2) = (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) := pow_two q11EdgeS001G012082P04AtanDown
  have hBridge8 : (q11EdgeS001G012082P04AtanDown ^ 2) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P04AtanDown ^ 2)) = N3.frac (-939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P04AtanH4 = N3.frac (3316092099443300746376759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bd9df6389b7afbb4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-939322721881053785025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-939322721881053785025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH5) = N3.frac (-939322721881053785025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-939322721881053785025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3316092099443300746376759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH5)) = N3.frac (3316092099443300746376759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3316092099443300746376759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3316092099443300746376759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH5)) = q11EdgeS001G012082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P04AtanDown ^ 2) 4 1 q11EdgeS001G012082P04AtanH5 q11EdgeS001G012082P04AtanH4 q11EdgeS001G012082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5546a8f042b91f4a : q11EdgeS001G012082P04AtanH3 = N3.frac (1002359690709662270113244681513432217068842996871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanH3_exact : hsum (-q11EdgeS001G012082P04AtanDown ^ 2) 3 3 = q11EdgeS001G012082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30648372255 : Int) * (30648372255 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04AtanDown ^ 2) = (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) := pow_two q11EdgeS001G012082P04AtanDown
  have hBridge8 : (q11EdgeS001G012082P04AtanDown ^ 2) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P04AtanDown ^ 2)) = N3.frac (-939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P04AtanH3 = N3.frac (1002359690709662270113244681513432217068842996871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5546a8f042b91f4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P04AtanH4 = N3.frac (3316092099443300746376759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bd9df6389b7afbb4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-939322721881053785025 : Int) * (3316092099443300746376759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-346097850761926593112662997001765563515803775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH4) = N3.frac (-346097850761926593112662997001765563515803775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-346097850761926593112662997001765563515803775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1002359690709662270113244681513432217068842996871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH4)) = N3.frac (1002359690709662270113244681513432217068842996871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1002359690709662270113244681513432217068842996871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1002359690709662270113244681513432217068842996871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH4)) = q11EdgeS001G012082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P04AtanDown ^ 2) 3 2 q11EdgeS001G012082P04AtanH4 q11EdgeS001G012082P04AtanH3 q11EdgeS001G012082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8b73e28db201fd01 : q11EdgeS001G012082P04AtanH2 = N3.frac (2121030178646587390609854574362320420803853921686629340293149167021899293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanH2_exact : hsum (-q11EdgeS001G012082P04AtanDown ^ 2) 2 4 = q11EdgeS001G012082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30648372255 : Int) * (30648372255 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04AtanDown ^ 2) = (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) := pow_two q11EdgeS001G012082P04AtanDown
  have hBridge8 : (q11EdgeS001G012082P04AtanDown ^ 2) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P04AtanDown ^ 2)) = N3.frac (-939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P04AtanH2 = N3.frac (2121030178646587390609854574362320420803853921686629340293149167021899293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8b73e28db201fd01
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P04AtanH3 = N3.frac (1002359690709662270113244681513432217068842996871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5546a8f042b91f4a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-939322721881053785025 : Int) * (1002359690709662270113244681513432217068842996871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-941539232981251184010046243800683710217528348369943739381658781656775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH3) = N3.frac (-941539232981251184010046243800683710217528348369943739381658781656775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-941539232981251184010046243800683710217528348369943739381658781656775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2121030178646587390609854574362320420803853921686629340293149167021899293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH3)) = N3.frac (2121030178646587390609854574362320420803853921686629340293149167021899293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2121030178646587390609854574362320420803853921686629340293149167021899293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2121030178646587390609854574362320420803853921686629340293149167021899293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH3)) = q11EdgeS001G012082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P04AtanDown ^ 2) 2 3 q11EdgeS001G012082P04AtanH3 q11EdgeS001G012082P04AtanH2 q11EdgeS001G012082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0dcdfd3a5c01deeb : q11EdgeS001G012082P04AtanH1 = N3.frac (641269451543727333581081162838510259666334675331789190861402534287521791858656106517296852318997) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanH1_exact : hsum (-q11EdgeS001G012082P04AtanDown ^ 2) 1 5 = q11EdgeS001G012082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30648372255 : Int) * (30648372255 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04AtanDown ^ 2) = (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) := pow_two q11EdgeS001G012082P04AtanDown
  have hBridge8 : (q11EdgeS001G012082P04AtanDown ^ 2) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P04AtanDown ^ 2)) = N3.frac (-939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P04AtanH1 = N3.frac (641269451543727333581081162838510259666334675331789190861402534287521791858656106517296852318997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0dcdfd3a5c01deeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P04AtanH2 = N3.frac (2121030178646587390609854574362320420803853921686629340293149167021899293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8b73e28db201fd01
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-939322721881053785025 : Int) * (2121030178646587390609854574362320420803853921686629340293149167021899293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-398466368119634046432153240100112434670014761099258366410358105085078345434061306432404297465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH2) = N3.frac (-398466368119634046432153240100112434670014761099258366410358105085078345434061306432404297465) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-398466368119634046432153240100112434670014761099258366410358105085078345434061306432404297465 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (641269451543727333581081162838510259666334675331789190861402534287521791858656106517296852318997 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH2)) = N3.frac (641269451543727333581081162838510259666334675331789190861402534287521791858656106517296852318997) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (641269451543727333581081162838510259666334675331789190861402534287521791858656106517296852318997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (641269451543727333581081162838510259666334675331789190861402534287521791858656106517296852318997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH2)) = q11EdgeS001G012082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P04AtanDown ^ 2) 1 4 q11EdgeS001G012082P04AtanH2 q11EdgeS001G012082P04AtanH1 q11EdgeS001G012082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9caafc29c3bfcdb0 : q11EdgeS001G012082P04AtanH0 = N3.frac (193972300213604252062456122070658570202450689832706845326373257120557226353641714920475726668958894483095726817711449273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanH0_exact : hsum (-q11EdgeS001G012082P04AtanDown ^ 2) 0 6 = q11EdgeS001G012082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30648372255 : Int) * (30648372255 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P04AtanDown ^ 2) = (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) := pow_two q11EdgeS001G012082P04AtanDown
  have hBridge8 : (q11EdgeS001G012082P04AtanDown ^ 2) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P04AtanDown ^ 2)) = N3.frac (-939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P04AtanH0 = N3.frac (193972300213604252062456122070658570202450689832706845326373257120557226353641714920475726668958894483095726817711449273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9caafc29c3bfcdb0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P04AtanH1 = N3.frac (641269451543727333581081162838510259666334675331789190861402534287521791858656106517296852318997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0dcdfd3a5c01deeb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-939322721881053785025 : Int) * (641269451543727333581081162838510259666334675331789190861402534287521791858656106517296852318997 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-200786322227741495654987542849158628982265292146875853275932775565690536296538972573777435113969794799335918520539975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH1) = N3.frac (-200786322227741495654987542849158628982265292146875853275932775565690536296538972573777435113969794799335918520539975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-200786322227741495654987542849158628982265292146875853275932775565690536296538972573777435113969794799335918520539975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193972300213604252062456122070658570202450689832706845326373257120557226353641714920475726668958894483095726817711449273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH1)) = N3.frac (193972300213604252062456122070658570202450689832706845326373257120557226353641714920475726668958894483095726817711449273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193972300213604252062456122070658570202450689832706845326373257120557226353641714920475726668958894483095726817711449273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193972300213604252062456122070658570202450689832706845326373257120557226353641714920475726668958894483095726817711449273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P04AtanDown ^ 2)) * q11EdgeS001G012082P04AtanH1)) = q11EdgeS001G012082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P04AtanDown ^ 2) 0 5 q11EdgeS001G012082P04AtanH1 q11EdgeS001G012082P04AtanH0 q11EdgeS001G012082P04AtanH1_exact hBridge33
theorem q11EdgeS001G012082P04AtanP0_exact : (q11EdgeS001G012082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G012082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b8371aa6eeed0e6b : q11EdgeS001G012082P04AtanP1 = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanP1_exact : (q11EdgeS001G012082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G012082P04AtanP1 = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b8371aa6eeed0e6b
  have hBridge2 : q11EdgeS001G012082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30648372255 : Int) * (30648372255 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P04AtanDown ^ 2) = (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) := pow_two q11EdgeS001G012082P04AtanDown
  have hBridge10 : (q11EdgeS001G012082P04AtanDown ^ 2) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (939322721881053785025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P04AtanP0 * (q11EdgeS001G012082P04AtanDown ^ 2)) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (939322721881053785025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (939322721881053785025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P04AtanP0 * (q11EdgeS001G012082P04AtanDown ^ 2)) = q11EdgeS001G012082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P04AtanDown ^ 2) 0 q11EdgeS001G012082P04AtanP0 q11EdgeS001G012082P04AtanP1 q11EdgeS001G012082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ef83b684589db54 : q11EdgeS001G012082P04AtanP2 = N3.frac (882327175842031519170319878156878914250625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanP2_exact : (q11EdgeS001G012082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G012082P04AtanP2 = N3.frac (882327175842031519170319878156878914250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ef83b684589db54
  have hBridge2 : q11EdgeS001G012082P04AtanP1 = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b8371aa6eeed0e6b
  have hBridge3 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30648372255 : Int) * (30648372255 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P04AtanDown ^ 2) = (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) := pow_two q11EdgeS001G012082P04AtanDown
  have hBridge10 : (q11EdgeS001G012082P04AtanDown ^ 2) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (939322721881053785025 : Int) * (939322721881053785025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (882327175842031519170319878156878914250625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P04AtanP1 * (q11EdgeS001G012082P04AtanDown ^ 2)) = N3.frac (882327175842031519170319878156878914250625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (882327175842031519170319878156878914250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (882327175842031519170319878156878914250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P04AtanP1 * (q11EdgeS001G012082P04AtanDown ^ 2)) = q11EdgeS001G012082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P04AtanDown ^ 2) 1 q11EdgeS001G012082P04AtanP1 q11EdgeS001G012082P04AtanP2 q11EdgeS001G012082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_47f5d3090cf021f2 : q11EdgeS001G012082P04AtanP3 = N3.frac (828789964401560210660869141841069142891537739091750567721890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanP3_exact : (q11EdgeS001G012082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G012082P04AtanP3 = N3.frac (828789964401560210660869141841069142891537739091750567721890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_47f5d3090cf021f2
  have hBridge2 : q11EdgeS001G012082P04AtanP2 = N3.frac (882327175842031519170319878156878914250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1ef83b684589db54
  have hBridge3 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30648372255 : Int) * (30648372255 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P04AtanDown ^ 2) = (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) := pow_two q11EdgeS001G012082P04AtanDown
  have hBridge10 : (q11EdgeS001G012082P04AtanDown ^ 2) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (882327175842031519170319878156878914250625 : Int) * (939322721881053785025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (828789964401560210660869141841069142891537739091750567721890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P04AtanP2 * (q11EdgeS001G012082P04AtanDown ^ 2)) = N3.frac (828789964401560210660869141841069142891537739091750567721890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (828789964401560210660869141841069142891537739091750567721890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (828789964401560210660869141841069142891537739091750567721890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P04AtanP2 * (q11EdgeS001G012082P04AtanDown ^ 2)) = q11EdgeS001G012082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P04AtanDown ^ 2) 2 q11EdgeS001G012082P04AtanP2 q11EdgeS001G012082P04AtanP3 q11EdgeS001G012082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1d0f29bfb2232512 : q11EdgeS001G012082P04AtanP4 = N3.frac (778501245229375208850030443157283130925314602295173109995238816583954951705312890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanP4_exact : (q11EdgeS001G012082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G012082P04AtanP4 = N3.frac (778501245229375208850030443157283130925314602295173109995238816583954951705312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1d0f29bfb2232512
  have hBridge2 : q11EdgeS001G012082P04AtanP3 = N3.frac (828789964401560210660869141841069142891537739091750567721890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_47f5d3090cf021f2
  have hBridge3 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30648372255 : Int) * (30648372255 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P04AtanDown ^ 2) = (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) := pow_two q11EdgeS001G012082P04AtanDown
  have hBridge10 : (q11EdgeS001G012082P04AtanDown ^ 2) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (828789964401560210660869141841069142891537739091750567721890625 : Int) * (939322721881053785025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (778501245229375208850030443157283130925314602295173109995238816583954951705312890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P04AtanP3 * (q11EdgeS001G012082P04AtanDown ^ 2)) = N3.frac (778501245229375208850030443157283130925314602295173109995238816583954951705312890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (778501245229375208850030443157283130925314602295173109995238816583954951705312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (778501245229375208850030443157283130925314602295173109995238816583954951705312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P04AtanP3 * (q11EdgeS001G012082P04AtanDown ^ 2)) = q11EdgeS001G012082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P04AtanDown ^ 2) 3 q11EdgeS001G012082P04AtanP3 q11EdgeS001G012082P04AtanP4 q11EdgeS001G012082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8ad1a3037e6f4023 : q11EdgeS001G012082P04AtanP5 = N3.frac (731263908656646459062970628872554221038368173906265911787824843087366309257353345462307391312080087890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanP5_exact : (q11EdgeS001G012082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G012082P04AtanP5 = N3.frac (731263908656646459062970628872554221038368173906265911787824843087366309257353345462307391312080087890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8ad1a3037e6f4023
  have hBridge2 : q11EdgeS001G012082P04AtanP4 = N3.frac (778501245229375208850030443157283130925314602295173109995238816583954951705312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1d0f29bfb2232512
  have hBridge3 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30648372255 : Int) * (30648372255 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P04AtanDown ^ 2) = (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) := pow_two q11EdgeS001G012082P04AtanDown
  have hBridge10 : (q11EdgeS001G012082P04AtanDown ^ 2) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (778501245229375208850030443157283130925314602295173109995238816583954951705312890625 : Int) * (939322721881053785025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (731263908656646459062970628872554221038368173906265911787824843087366309257353345462307391312080087890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P04AtanP4 * (q11EdgeS001G012082P04AtanDown ^ 2)) = N3.frac (731263908656646459062970628872554221038368173906265911787824843087366309257353345462307391312080087890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (731263908656646459062970628872554221038368173906265911787824843087366309257353345462307391312080087890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (731263908656646459062970628872554221038368173906265911787824843087366309257353345462307391312080087890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P04AtanP4 * (q11EdgeS001G012082P04AtanDown ^ 2)) = q11EdgeS001G012082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P04AtanDown ^ 2) 4 q11EdgeS001G012082P04AtanP4 q11EdgeS001G012082P04AtanP5 q11EdgeS001G012082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7a2bb6f1a39a2676 : q11EdgeS001G012082P04AtanP6 = N3.frac (686892805092739441236158907336342780514363883298829660579698627425018805049195427247963443579087163912882987832594824462890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanP6_exact : (q11EdgeS001G012082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G012082P04AtanP6 = N3.frac (686892805092739441236158907336342780514363883298829660579698627425018805049195427247963443579087163912882987832594824462890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7a2bb6f1a39a2676
  have hBridge2 : q11EdgeS001G012082P04AtanP5 = N3.frac (731263908656646459062970628872554221038368173906265911787824843087366309257353345462307391312080087890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8ad1a3037e6f4023
  have hBridge3 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30648372255 : Int) * (30648372255 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (939322721881053785025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P04AtanDown ^ 2) = (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanDown) := pow_two q11EdgeS001G012082P04AtanDown
  have hBridge10 : (q11EdgeS001G012082P04AtanDown ^ 2) = N3.frac (939322721881053785025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (731263908656646459062970628872554221038368173906265911787824843087366309257353345462307391312080087890625 : Int) * (939322721881053785025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (686892805092739441236158907336342780514363883298829660579698627425018805049195427247963443579087163912882987832594824462890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P04AtanP5 * (q11EdgeS001G012082P04AtanDown ^ 2)) = N3.frac (686892805092739441236158907336342780514363883298829660579698627425018805049195427247963443579087163912882987832594824462890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (686892805092739441236158907336342780514363883298829660579698627425018805049195427247963443579087163912882987832594824462890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (686892805092739441236158907336342780514363883298829660579698627425018805049195427247963443579087163912882987832594824462890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P04AtanP5 * (q11EdgeS001G012082P04AtanDown ^ 2)) = q11EdgeS001G012082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P04AtanDown ^ 2) 5 q11EdgeS001G012082P04AtanP5 q11EdgeS001G012082P04AtanP6 q11EdgeS001G012082P04AtanP5_exact hBridge19
def q11EdgeS001G012082P04AtanSeries : QI := ⟨((23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405 : Rat) / (1001 * 2 ^ 507)), ((23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G012082P04AtanShifted : QI := ⟨((23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405 : Rat) / (1001 * 2 ^ 507)), ((23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS001G012082P04AtanPositive : QI := ⟨((60601681070153581319311106153504003162477119902291761116004748944988466931085575137526951060130089789970929134759161363158262309510079546287692636697105926447255234733469 : Rat) / (95462799072265625 * 2 ^ 507)), ((60601681070189959906846219261489482728284094498797868682585659948496371144764807513956696743940159270251912019756319476269659961296699792198077979577268422652173560912483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G012082P04AtanValue : QI := ⟨((416468866521 : Rat) / 274877906944), ((832937733043 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_7a3c5c890b56dc26 : q11EdgeS001G012082P04AtanSeries.lo = N3.frac (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0dd087c81ceb9eb3 : q11EdgeS001G012082P04AtanSeries.hi = N3.frac (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanSeries_exact : atser q11EdgeS001G012082P04AtanRatio = q11EdgeS001G012082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082P04AtanRatio q11EdgeS001G012082P04AtanDown q11EdgeS001G012082P04AtanUp q11EdgeS001G012082P04AtanH0 q11EdgeS001G012082P04AtanP6 q11EdgeS001G012082P04AtanSeries
    q11EdgeS001G012082P04AtanDown_exact q11EdgeS001G012082P04AtanUp_exact q11EdgeS001G012082P04AtanH0_exact q11EdgeS001G012082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P04AtanDown = N3.frac (30648372255) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G012082P04AtanUp = N3.frac (61296744511) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P04AtanH0 = N3.frac (193972300213604252062456122070658570202450689832706845326373257120557226353641714920475726668958894483095726817711449273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9caafc29c3bfcdb0
  have hBridge7 : q11EdgeS001G012082P04AtanP6 = N3.frac (686892805092739441236158907336342780514363883298829660579698627425018805049195427247963443579087163912882987832594824462890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7a2bb6f1a39a2676
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (30648372255 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30648372255 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (30648372255 : Int) * (193972300213604252062456122070658570202450689832706845326373257120557226353641714920475726668958894483095726817711449273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (5944935264105159132461006738825265272570759455274343069849394553307667286316707553779327792641883351411183640309007024494453120615 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanH0) = N3.frac (5944935264105159132461006738825265272570759455274343069849394553307667286316707553779327792641883351411183640309007024494453120615) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30648372255 : Int) * (686892805092739441236158907336342780514363883298829660579698627425018805049195427247963443579087163912882987832594824462890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (21052146389763438192726495558378284027485984669869908843281902629034528437523015042539353809443552932694240201350001802725052308349609375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanP6) = N3.frac (21052146389763438192726495558378284027485984669869908843281902629034528437523015042539353809443552932694240201350001802725052308349609375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (21052146389763438192726495558378284027485984669869908843281902629034528437523015042539353809443552932694240201350001802725052308349609375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (21052146389763438192726495558378284027485984669869908843281902629034528437523015042539353809443552932694240201350001802725052308349609375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanP6) / (13 : Rat)) = N3.frac (21052146389763438192726495558378284027485984669869908843281902629034528437523015042539353809443552932694240201350001802725052308349609375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((5944935264105159132461006738825265272570759455274343069849394553307667286316707553779327792641883351411183640309007024494453120615 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (21052146389763438192726495558378284027485984669869908843281902629034528437523015042539353809443552932694240201350001802725052308349609375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanH0) - ((q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanP6) / (13 : Rat))) = N3.frac (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((5944935264105159132461006738825265272570759455274343069849394553307667286316707553779327792641883351411183640309007024494453120615 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (21052146389763438192726495558378284027485984669869908843281902629034528437523015042539353809443552932694240201350001802725052308349609375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (23357703644321286370546904536316330369434983591091433705416329684152125694027844067806038818709616341663023321024837936996194212752321159868100676888531155 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanH0) + ((q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanP6) / (13 : Rat))) = N3.frac (23357703644321286370546904536316330369434983591091433705416329684152125694027844067806038818709616341663023321024837936996194212752321159868100676888531155) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((61296744511 : Int) * 549755813888 - (30648372255 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G012082P04AtanUp - q11EdgeS001G012082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((23357703644321286370546904536316330369434983591091433705416329684152125694027844067806038818709616341663023321024837936996194212752321159868100676888531155 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanH0) + ((q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P04AtanUp - q11EdgeS001G012082P04AtanDown)) = N3.frac (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082P04AtanSeries.lo = N3.frac (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a3c5c890b56dc26
  have hBridge52 : q11EdgeS001G012082P04AtanSeries.hi = N3.frac (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0dd087c81ceb9eb3
  have hInt53 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanH0) - ((q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanP6) / (13 : Rat))) = q11EdgeS001G012082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanH0) + ((q11EdgeS001G012082P04AtanDown * q11EdgeS001G012082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P04AtanUp - q11EdgeS001G012082P04AtanDown)) = q11EdgeS001G012082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a022b7b36d6e0fd9 : q11EdgeS001G012082P04AtanShifted.lo = N3.frac (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_806368c560e3c5be : q11EdgeS001G012082P04AtanShifted.hi = N3.frac (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanShifted_exact : atanS q11EdgeS001G012082P04AtanReduced = q11EdgeS001G012082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082P04AtanReduced q11EdgeS001G012082P04AtanRatio q11EdgeS001G012082P04AtanIndex q11EdgeS001G012082P04AtanSeries q11EdgeS001G012082P04AtanShifted
    q11EdgeS001G012082P04AtanIndex_exact q11EdgeS001G012082P04AtanRatio_exact q11EdgeS001G012082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P04AtanSeries.lo = N3.frac (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a3c5c890b56dc26
  have hBridge5 : q11EdgeS001G012082P04AtanSeries.hi = N3.frac (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0dd087c81ceb9eb3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082P04AtanSeries.lo) = N3.frac (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083 : Int) * 1) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083 : Int) * 1 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082P04AtanSeries.hi) = N3.frac (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082P04AtanShifted.lo = N3.frac (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a022b7b36d6e0fd9
  have hBridge17 : q11EdgeS001G012082P04AtanShifted.hi = N3.frac (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_806368c560e3c5be
  have hInt18 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082P04AtanSeries.lo) = q11EdgeS001G012082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082P04AtanSeries.hi) = q11EdgeS001G012082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8a78525d5010a53c : q11EdgeS001G012082P04AtanPositive.lo = N3.frac (60601681070153581319311106153504003162477119902291761116004748944988466931085575137526951060130089789970929134759161363158262309510079546287692636697105926447255234733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a2ff81801150fd4 : q11EdgeS001G012082P04AtanPositive.hi = N3.frac (60601681070189959906846219261489482728284094498797868682585659948496371144764807513956696743940159270251912019756319476269659961296699792198077979577268422652173560912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P04AtanPositive_exact : atanP q11EdgeS001G012082P04AtanMagnitude = q11EdgeS001G012082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082P04AtanMagnitude q11EdgeS001G012082P04AtanReduced q11EdgeS001G012082P04AtanShifted q11EdgeS001G012082P04AtanPositive
    q11EdgeS001G012082P04AtanReduced_exact q11EdgeS001G012082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P04AtanMagnitude = N3.frac (201821805933669884731) (11251376850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11251376850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11251376849999999999 rfl
  have hInt7 : (1 : Int) * 11251376850000000000 < (201821805933669884731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190570429083669884730 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082P04AtanShifted.lo = N3.frac (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a022b7b36d6e0fd9
  have hBridge24 : q11EdgeS001G012082P04AtanShifted.hi = N3.frac (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_806368c560e3c5be
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (23357703644702740264451483176894086573905559698519942829050074327952176489509411097903522386304883237313237610957819718985028200730634566075982460774224083 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60601681070153581319311106153504003162477119902291761116004748944988466931085575137526951060130089789970929134759161363158262309510079546287692636697105926447255234733469 : Int) * 100000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P04AtanShifted.hi) = N3.frac (60601681070153581319311106153504003162477119902291761116004748944988466931085575137526951060130089789970929134759161363158262309510079546287692636697105926447255234733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) - (23357703644321283128516360512746848689554667600835693472574690524186163828614839196488659440165299790602536666717686302083203204852043540210045191048687405 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (60601681070189959906846219261489482728284094498797868682585659948496371144764807513956696743940159270251912019756319476269659961296699792198077979577268422652173560912483 : Int) * 200000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P04AtanShifted.lo) = N3.frac (60601681070189959906846219261489482728284094498797868682585659948496371144764807513956696743940159270251912019756319476269659961296699792198077979577268422652173560912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082P04AtanPositive.lo = N3.frac (60601681070153581319311106153504003162477119902291761116004748944988466931085575137526951060130089789970929134759161363158262309510079546287692636697105926447255234733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a78525d5010a53c
  have hBridge46 : q11EdgeS001G012082P04AtanPositive.hi = N3.frac (60601681070189959906846219261489482728284094498797868682585659948496371144764807513956696743940159270251912019756319476269659961296699792198077979577268422652173560912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a2ff81801150fd4
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (60601681070153581319311106153504003162477119902291761116004748944988466931085575137526951060130089789970929134759161363158262309510079546287692636697105926447255234733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60601681070153581319311106153504003162477119902291761116004748944988466931085575137526951060130089789970929134759161363158262309510079546287692636697105926447255234733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P04AtanShifted.hi) = q11EdgeS001G012082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (60601681070189959906846219261489482728284094498797868682585659948496371144764807513956696743940159270251912019756319476269659961296699792198077979577268422652173560912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (60601681070189959906846219261489482728284094498797868682585659948496371144764807513956696743940159270251912019756319476269659961296699792198077979577268422652173560912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P04AtanShifted.lo) = q11EdgeS001G012082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082P04AtanValue_exact : atanI q11EdgeS001G012082P04AtanArgument = q11EdgeS001G012082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082P04AtanArgument q11EdgeS001G012082P04AtanMagnitude q11EdgeS001G012082P04AtanPositive q11EdgeS001G012082P04AtanValue
    q11EdgeS001G012082P04AtanMagnitude_exact q11EdgeS001G012082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P04AtanArgument = N3.frac (201821805933669884731) (11251376850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (11251376850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11251376849999999999 rfl
  have hInt7 : (0 : Int) * 11251376850000000000 ≤ (201821805933669884731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201821805933669884731 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P04AtanPositive.lo = N3.frac (60601681070153581319311106153504003162477119902291761116004748944988466931085575137526951060130089789970929134759161363158262309510079546287692636697105926447255234733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a78525d5010a53c
  have hBridge10 : q11EdgeS001G012082P04AtanPositive.hi = N3.frac (60601681070189959906846219261489482728284094498797868682585659948496371144764807513956696743940159270251912019756319476269659961296699792198077979577268422652173560912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a2ff81801150fd4
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1665875466084 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (60601681070153581319311106153504003162477119902291761116004748944988466931085575137526951060130089789970929134759161363158262309510079546287692636697105926447255234733469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 34287109871123016693564967434478550415480595583837297355976030338866083872452744010076556047410495704271699131978968600435855545290607125635162419082931749133473697234944 rfl
  have hInt13 : (60601681070153581319311106153504003162477119902291761116004748944988466931085575137526951060130089789970929134759161363158262309510079546287692636697105926447255234733469 : Int) * 1099511627776 < ((1665875466084 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5711229954365728568681161551415330826815042698500445005752175953421879142697148927400901989921414223804931371093390177398940277492977816337272347969868250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G012082P04AtanPositive.lo) = N3.frac (1665875466084) 1099511627776 := root129_rdn_cert (1665875466084 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1665875466086 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (60601681070189959906846219261489482728284094498797868682585659948496371144764807513956696743940159270251912019756319476269659961296699792198077979577268422652173560912483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34287450042558188348707940020997018791496090158627311270213232111320236991733303184318801893480411516616994710064169956931920920992217557242085953687303023354471207927807 rfl
  have hInt17 : (60601681070189959906846219261489482728284094498797868682585659948496371144764807513956696743940159270251912019756319476269659961296699792198077979577268422652173560912483 : Int) * 1099511627776 ≤ (1665875466086 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5710889782930556913538188964896862450799548123710431091514974180967726023416589753158656143851498411459635793008188820902874901791367384730348813365496976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G012082P04AtanPositive.hi) = N3.frac (1665875466086) 1099511627776 := root129_rup_cert (1665875466086 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082P04AtanValue.lo = N3.frac (416468866521) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G012082P04AtanValue.hi = N3.frac (832937733043) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1665875466084 : Int) * 274877906944 = (416468866521 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082P04AtanPositive.lo) = q11EdgeS001G012082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665875466086 : Int) * 549755813888 = (832937733043 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082P04AtanPositive.hi) = q11EdgeS001G012082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082P04 : EV := ⟨⟨((-374090383483 : Rat) / 549755813888), ((-748180765655 : Rat) / 1099511627776)⟩, ⟨((1107634235033 : Rat) / 2199023255552), ((553817118309 : Rat) / 1099511627776)⟩, ⟨((416468866521 : Rat) / 274877906944), ((832937733043 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G012082P04AtU_exact : edge q11EdgeS001G012082P04U q11EdgeS001G012082Y = q11EdgeS001G012082P04 := by
  refine q11Edge082_exact q11EdgeS001G012082P04U q11EdgeS001G012082Y q11EdgeS001G012082P04LogArgument q11EdgeS001G012082P04AtanArgument q11EdgeS001G012082P04LogValue q11EdgeS001G012082P04AtanValue q11EdgeS001G012082P04
    q11EdgeS001G012082P04LogArgument_exact q11EdgeS001G012082P04AtanArgument_exact q11EdgeS001G012082P04LogValue_exact q11EdgeS001G012082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P04U = N3.frac (8274694043280465273971) (5008115926149227645000) := rfl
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
  have hInt18 : (0 : Int) * 5008115926149227645000 ≤ (8274694043280465273971 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8274694043280465273971 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082P04LogValue.lo = N3.frac (1107634235033) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G012082P04LogValue.hi = N3.frac (553817118309) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1107634235033 : Int) * (2199023255552 : Int) = (1107634235033 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.lo) = N3.frac (1107634235033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (553817118309 : Int) * (1099511627776 : Int) = (553817118309 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.hi) = N3.frac (553817118309) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082P04AtanValue.lo = N3.frac (416468866521) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G012082P04AtanValue.hi = N3.frac (832937733043) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1107634235033 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1091389020519 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1091389020519) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8274694043280465273971 : Int) * (-1091389020519 : Int) * (11012963388102494182878258135040000 : Int) = (-9030910226990270788965802675610949 : Int) * 5008115926149227645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9030910226990270788965802675610949) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (416468866521 : Int) * (2150969411738768395093409792 : Int) = (300187147975507651551328125 : Int) * 1001623185229845529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082P04AtanValue.lo) = N3.frac (300187147975507651551328125) (2150969411738768395093409792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9030910226990270788965802675610949 : Int) * 2150969411738768395093409792 + (300187147975507651551328125 : Int) * 11012963388102494182878258135040000) * (11012963388102494182878258135040000 : Int) = (-7493952029355671613023002675610949 : Int) * 11012963388102494182878258135040000 * 2150969411738768395093409792 := rfl
  have hBridge57 : ((q11EdgeS001G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P04AtanValue.lo)) = N3.frac (-7493952029355671613023002675610949) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((553817118309 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-545694509467 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.hi) - (1 : Rat)) = N3.frac (-545694509467) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8274694043280465273971 : Int) * (-545694509467 : Int) * (5506481694051247091439129067520000 : Int) = (-4515455106937440365183132608183457 : Int) * 5008115926149227645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4515455106937440365183132608183457) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (330918371036733599245139968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (832937733043 : Int) * (330918371036733599245139968 : Int) = (46182638150133545725546875 : Int) * 1001623185229845529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082P04AtanValue.hi) = N3.frac (46182638150133545725546875) (330918371036733599245139968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (330918371036733599245139968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4515455106937440365183132608183457 : Int) * 330918371036733599245139968 + (46182638150133545725546875 : Int) * 5506481694051247091439129067520000) * (5506481694051247091439129067520000 : Int) = (-3746976008119218164310032608183457 : Int) * 5506481694051247091439129067520000 * 330918371036733599245139968 := rfl
  have hBridge77 : ((q11EdgeS001G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P04AtanValue.hi)) = N3.frac (-3746976008119218164310032608183457) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11012963388102494182878258135040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-748180766966 : Int) * 11012963388102494182878258135040000 ≤ (-7493952029355671613023002675610949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6888985470771404888158168810520576 rfl
  have hInt80 : (-7493952029355671613023002675610949 : Int) * 1099511627776 < ((-748180766966 : Int)+1) * 11012963388102494182878258135040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4123977917331089294720089324519423 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P04AtanValue.lo))) = N3.frac (-748180766966) 1099511627776 := root129_rdn_cert (-748180766966 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5506481694051247091439129067520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-748180765655 : Int)-1) * 5506481694051247091439129067520000 < (-3746976008119218164310032608183457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1229833265580047703487296588218367 rfl
  have hInt84 : (-3746976008119218164310032608183457 : Int) * 1099511627776 ≤ (-748180765655 : Int) * 5506481694051247091439129067520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4276648428471199387951832479301632 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P04AtanValue.hi))) = N3.frac (-748180765655) 1099511627776 := root129_rup_cert (-748180765655 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082P04.g.lo = N3.frac (-374090383483) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-748180766966 : Int) * 549755813888 = (-374090383483 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P04AtanValue.lo))) = q11EdgeS001G012082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082P04.g.hi = N3.frac (-748180765655) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-748180765655 : Int) * 1099511627776 = (-748180765655 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P04AtanValue.hi))) = q11EdgeS001G012082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082P04.l.lo = N3.frac (1107634235033) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1107634235033 : Int) * 2199023255552 = (1107634235033 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.lo) = q11EdgeS001G012082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082P04.l.hi = N3.frac (553817118309) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (553817118309 : Int) * 1099511627776 = (553817118309 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P04LogValue.hi) = q11EdgeS001G012082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082P04.a.lo = N3.frac (416468866521) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (416468866521 : Int) * 274877906944 = (416468866521 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G012082P04AtanValue.lo = q11EdgeS001G012082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082P04.a.hi = N3.frac (832937733043) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (832937733043 : Int) * 549755813888 = (832937733043 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G012082P04AtanValue.hi = q11EdgeS001G012082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082P04_exact : edge (q11EdgeS001G012082X - pinnedEdge 4) q11EdgeS001G012082Y = q11EdgeS001G012082P04 := by
  rw [q11EdgeS001G012082P04U_exact]
  exact q11EdgeS001G012082P04AtU_exact

end Li2Lean.P0.Q11Data
end
