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
def q11EdgeS001G012082P00U : Rat := ((10778752006355079096471 : Rat) / 5008115926149227645000)
def q11EdgeS001G012082P00LogArgument : Rat := ((116394298456099466548599498706402661724653841 : Rat) / 25081225129749536167070217430032246025000000)
def q11EdgeS001G012082P00AtanArgument : Rat := ((3592917335451693032157 : Rat) / 153768816950000000000)
theorem q11EdgeS001G012082P00U_exact : q11EdgeS001G012082X - pinnedEdge 0 = q11EdgeS001G012082P00U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 32 - (8 : Int) * 5008115926149227645000) * (5008115926149227645000 : Int) = (10778752006355079096471 : Int) * 5008115926149227645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G012082X - pinnedEdge 0) = N3.frac (10778752006355079096471) (5008115926149227645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082P00U = N3.frac (10778752006355079096471) (5008115926149227645000) := rfl
  have hInt9 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10778752006355079096471 : Int) * 5008115926149227645000 = (10778752006355079096471 : Int) * 5008115926149227645000 := rfl
  have hBridge12 : (q11EdgeS001G012082X - pinnedEdge 0) = q11EdgeS001G012082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082P00LogArgument_exact : q11EdgeS001G012082P00U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082P00LogArgument := by
  have hBridge1 : q11EdgeS001G012082P00U = N3.frac (10778752006355079096471) (5008115926149227645000) := rfl
  have hInt2 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10778752006355079096471 : Int) * (10778752006355079096471 : Int) * (25081225129749536167070217430032246025000000 : Int) = (116181494814503643082876998706402661724653841 : Int) * 5008115926149227645000 * 5008115926149227645000 := rfl
  have hBridge6 : (q11EdgeS001G012082P00U * q11EdgeS001G012082P00U) = N3.frac (116181494814503643082876998706402661724653841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00U ^ 2) = (q11EdgeS001G012082P00U * q11EdgeS001G012082P00U) := pow_two q11EdgeS001G012082P00U
  have hBridge8 : (q11EdgeS001G012082P00U ^ 2) = N3.frac (116181494814503643082876998706402661724653841) (25081225129749536167070217430032246025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((116181494814503643082876998706402661724653841 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 25081225129749536167070217430032246025000000) * (25081225129749536167070217430032246025000000 : Int) = (116394298456099466548599498706402661724653841 : Int) * 25081225129749536167070217430032246025000000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082P00U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (116394298456099466548599498706402661724653841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082P00LogArgument = N3.frac (116394298456099466548599498706402661724653841) (25081225129749536167070217430032246025000000) := rfl
  have hInt23 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116394298456099466548599498706402661724653841 : Int) * 25081225129749536167070217430032246025000000 = (116394298456099466548599498706402661724653841 : Int) * 25081225129749536167070217430032246025000000 := rfl
  have hBridge26 : ((q11EdgeS001G012082P00U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082P00AtanArgument_exact : q11EdgeS001G012082P00U / q11EdgeS001G012082Y = q11EdgeS001G012082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G012082P00U = N3.frac (10778752006355079096471) (5008115926149227645000) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10778752006355079096471 : Int) * 1001623185229845529 * (153768816950000000000 : Int) = (3592917335451693032157 : Int) * 5008115926149227645000 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082P00U / q11EdgeS001G012082Y) = N3.frac (3592917335451693032157) (153768816950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082P00AtanArgument = N3.frac (3592917335451693032157) (153768816950000000000) := rfl
  have hInt10 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592917335451693032157 : Int) * 153768816950000000000 = (3592917335451693032157 : Int) * 153768816950000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082P00U / q11EdgeS001G012082Y) = q11EdgeS001G012082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082P00LogK : Int := 2
def q11EdgeS001G012082P00LogDown : Rat := ((637812167753 : Rat) / 549755813888)
def q11EdgeS001G012082P00LogUp : Rat := ((1275624335507 : Rat) / 1099511627776)
def q11EdgeS001G012082P00LogY : Rat := ((88056353865 : Rat) / 1187567981641)
theorem q11EdgeS001G012082P00LogK_exact : logRed q11EdgeS001G012082P00LogArgument = q11EdgeS001G012082P00LogK := by
  have hBridge1 : q11EdgeS001G012082P00LogArgument = N3.frac (116394298456099466548599498706402661724653841) (25081225129749536167070217430032246025000000) := rfl
  have hInt2 : (25081225129749536167070217430032246025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7309851626071279446167911099842294511947761 : Int) * 116394298456099466548599498706402661724653841 + (-33922786763137711506815103374984287850890016 : Int) * 25081225129749536167070217430032246025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082P00LogArgument.num = (116394298456099466548599498706402661724653841 : Int) ∧ q11EdgeS001G012082P00LogArgument.den = (25081225129749536167070217430032246025000000 : Nat) := N3.canonical hInt2 (7309851626071279446167911099842294511947761) (-33922786763137711506815103374984287850890016) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116394298456099466548599498706402661724653841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116394298456099466548599498706402661724653841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116394298456099466548599498706402661724653841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25081225129749536167070217430032246025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25081225129749536167070217430032246025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25081225129749536167070217430032246025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100324900518998144668280869720128984100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116394298456099466548599498706402661724653841 : Int) * 1 * (100324900518998144668280869720128984100000000 : Int) = (116394298456099466548599498706402661724653841 : Int) * 25081225129749536167070217430032246025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082P00LogArgument / pow2z (2 : Int)) = N3.frac (116394298456099466548599498706402661724653841) (100324900518998144668280869720128984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (100324900518998144668280869720128984100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100324900518998144668280869720128984099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116394298456099466548599498706402661724653841 : Int) * 3 ≤ (4 : Int) * 100324900518998144668280869720128984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52116706707694179027324982761307951226038477 rfl
  have hBridge42 : (q11EdgeS001G012082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100324900518998144668280869720128984100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100324900518998144668280869720128984099999999 rfl
  have hInt45 : (2 : Int) * 100324900518998144668280869720128984100000000 ≤ (116394298456099466548599498706402661724653841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148533094330302110309236756678950016973961523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G012082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G012082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116394298456099466548599498706402661724653841 : Int) - (Nat.log2 25081225129749536167070217430032246025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G012082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G012082P00LogDown_exact : rdn (q11EdgeS001G012082P00LogArgument / pow2z q11EdgeS001G012082P00LogK) = q11EdgeS001G012082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G012082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P00LogArgument = N3.frac (116394298456099466548599498706402661724653841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100324900518998144668280869720128984100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116394298456099466548599498706402661724653841 : Int) * 1 * (100324900518998144668280869720128984100000000 : Int) = (116394298456099466548599498706402661724653841 : Int) * 25081225129749536167070217430032246025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P00LogArgument / pow2z q11EdgeS001G012082P00LogK) = N3.frac (116394298456099466548599498706402661724653841) (100324900518998144668280869720128984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100324900518998144668280869720128984100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1275624335506 : Int) * 100324900518998144668280869720128984100000000 ≤ (116394298456099466548599498706402661724653841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58925319293254203663105370999896773440687616 rfl
  have hInt18 : (116394298456099466548599498706402661724653841 : Int) * 1099511627776 < ((1275624335506 : Int)+1) * 100324900518998144668280869720128984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41399581225743941005175498720232210659312383 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082P00LogArgument / pow2z q11EdgeS001G012082P00LogK)) = N3.frac (1275624335506) 1099511627776 := root129_rdn_cert (1275624335506 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P00LogDown = N3.frac (637812167753) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275624335506 : Int) * 549755813888 = (637812167753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082P00LogArgument / pow2z q11EdgeS001G012082P00LogK)) = q11EdgeS001G012082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P00LogUp_exact : rup (q11EdgeS001G012082P00LogArgument / pow2z q11EdgeS001G012082P00LogK) = q11EdgeS001G012082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G012082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P00LogArgument = N3.frac (116394298456099466548599498706402661724653841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100324900518998144668280869720128984100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116394298456099466548599498706402661724653841 : Int) * 1 * (100324900518998144668280869720128984100000000 : Int) = (116394298456099466548599498706402661724653841 : Int) * 25081225129749536167070217430032246025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P00LogArgument / pow2z q11EdgeS001G012082P00LogK) = N3.frac (116394298456099466548599498706402661724653841) (100324900518998144668280869720128984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100324900518998144668280869720128984100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1275624335507 : Int)-1) * 100324900518998144668280869720128984100000000 < (116394298456099466548599498706402661724653841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58925319293254203663105370999896773440687615 rfl
  have hInt18 : (116394298456099466548599498706402661724653841 : Int) * 1099511627776 ≤ (1275624335507 : Int) * 100324900518998144668280869720128984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41399581225743941005175498720232210659312384 rfl
  have hBridge19 : (rup (q11EdgeS001G012082P00LogArgument / pow2z q11EdgeS001G012082P00LogK)) = N3.frac (1275624335507) 1099511627776 := root129_rup_cert (1275624335507 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P00LogUp = N3.frac (1275624335507) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275624335507 : Int) * 1099511627776 = (1275624335507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082P00LogArgument / pow2z q11EdgeS001G012082P00LogK)) = q11EdgeS001G012082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P00LogY_exact : logCoordinate q11EdgeS001G012082P00LogDown = q11EdgeS001G012082P00LogY := by
  have hBridge1 : q11EdgeS001G012082P00LogDown = N3.frac (637812167753) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((637812167753 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88056353865 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082P00LogDown - (1 : Rat)) = N3.frac (88056353865) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((637812167753 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1187567981641 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082P00LogDown + (1 : Rat)) = N3.frac (1187567981641) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88056353865 : Int) * 549755813888 * (1187567981641 : Int) = (88056353865 : Int) * 549755813888 * (1187567981641 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082P00LogDown - (1 : Rat)) / (q11EdgeS001G012082P00LogDown + (1 : Rat))) = N3.frac (88056353865) (1187567981641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082P00LogDown = ((q11EdgeS001G012082P00LogDown - (1 : Rat)) / (q11EdgeS001G012082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082P00LogDown = N3.frac (88056353865) (1187567981641) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt23 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88056353865 : Int) * 1187567981641 = (88056353865 : Int) * 1187567981641 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082P00LogDown = q11EdgeS001G012082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082P00LogH0 : Rat := ((430401071398619471702071233043235981150243111413432523693042108939311137900156849270777430859920541602186236886581573826652 : Rat) / 429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877)
def q11EdgeS001G012082P00LogH1 : Rat := ((305628949243564678229412925816707048054063467543494811439716607366113257899482249827499615311745837 : Rat) / 913860317614271427528180020890826035556456017746892192920458699318774072040440065291447113922787751)
def q11EdgeS001G012082P00LogH2 : Rat := ((216845841136824854066343449885847920055685139783988035619304212884605185632 : Rat) / 1079969795073169028653922927743859755511100397366328479706369227313126828785)
def q11EdgeS001G012082P00LogH3 : Rat := ((21972936585063521187954931628596746063242103986071 : Rat) / 153152695543041727119664146762451974468692084812397)
def q11EdgeS001G012082P00LogH4 : Rat := ((15583280114311646547525716 : Rat) / 139621453390868972792235219)
def q11EdgeS001G012082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P00LogP1 : Rat := ((7753921455998100438225 : Rat) / 1410317711018878513052881)
def q11EdgeS001G012082P00LogP2 : Rat := ((60123297945787701830391663719534937041150625 : Rat) / 1988996046013528923632001906005869798294702400161)
def q11EdgeS001G012082P00LogP3 : Rat := ((466191329947209778125039639857776605127306703228129598670732640625 : Rat) / 2805116350839400074425773838295739624704156876276177869367192798215913841)
def q11EdgeS001G012082P00LogP4 : Rat := ((3614810955877959686706540181881294250481229458777629457059509477291343735464623937890625 : Rat) / 3956105271057452067221558531994917902841800942627238930391596100947073904936969979616654172825921)
def q11EdgeS001G012082P00LogP5 : Rat := ((28028960230159114375541242908029651214483840171529387161076463281662950705387022813883054257252832994619140625 : Rat) / 5579365330427465733934355994132301069762039310816844864218942006672777065719055741369171937606225956497137685648680528401)
def q11EdgeS001G012082P00LogP6 : Rat := ((217334356117948212509021079541643316096218623305282819613656670029142168217268732980935646605006580184574758542401712699785400390625 : Rat) / 7868677741746552246630502595357265372127687844314356968053217340875943782122175243085320745183699347198506305709108156051602476854053022735373281)
theorem q11EdgeS001G012082P00LogH6_exact : hsum (q11EdgeS001G012082P00LogY ^ 2) 6 0 = q11EdgeS001G012082P00LogH6 := by
  have hBridge1 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt2 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge6 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge8 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082P00LogH5_exact : hsum (q11EdgeS001G012082P00LogY ^ 2) 5 1 = q11EdgeS001G012082P00LogH5 := by
  have hBridge1 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt2 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge6 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge8 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7753921455998100438225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1410317711018878513052881 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH6)) = q11EdgeS001G012082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P00LogY ^ 2) 5 0 q11EdgeS001G012082P00LogH6 q11EdgeS001G012082P00LogH5 q11EdgeS001G012082P00LogH6_exact hBridge32
theorem q11EdgeS001G012082P00LogH4_exact : hsum (q11EdgeS001G012082P00LogY ^ 2) 4 2 = q11EdgeS001G012082P00LogH4 := by
  have hBridge1 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt2 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge6 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge8 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P00LogH4 = N3.frac (15583280114311646547525716) (139621453390868972792235219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15513494821207663643581691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7753921455998100438225 : Int) * (1 : Int) * (15513494821207663643581691 : Int) = (7753921455998100438225 : Int) * 1410317711018878513052881 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH5) = N3.frac (7753921455998100438225) (15513494821207663643581691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15513494821207663643581691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (139621453390868972792235219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15513494821207663643581691 + (7753921455998100438225 : Int) * 9) * (139621453390868972792235219 : Int) = (15583280114311646547525716 : Int) * 9 * 15513494821207663643581691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH5)) = N3.frac (15583280114311646547525716) (139621453390868972792235219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (139621453390868972792235219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139621453390868972792235219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15583280114311646547525716 : Int) * 139621453390868972792235219 = (15583280114311646547525716 : Int) * 139621453390868972792235219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH5)) = q11EdgeS001G012082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P00LogY ^ 2) 4 1 q11EdgeS001G012082P00LogH5 q11EdgeS001G012082P00LogH4 q11EdgeS001G012082P00LogH5_exact hBridge32
theorem q11EdgeS001G012082P00LogH3_exact : hsum (q11EdgeS001G012082P00LogY ^ 2) 3 3 = q11EdgeS001G012082P00LogH3 := by
  have hBridge1 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt2 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge6 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge8 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P00LogH3 = N3.frac (21972936585063521187954931628596746063242103986071) (153152695543041727119664146762451974468692084812397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P00LogH4 = N3.frac (15583280114311646547525716) (139621453390868972792235219) := rfl
  have hInt19 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139621453390868972792235219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21878956506148818159952020966064567781241726401771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7753921455998100438225 : Int) * (15583280114311646547525716 : Int) * (21878956506148818159952020966064567781241726401771 : Int) = (13425725559243289714701523218882611714339654900 : Int) * 1410317711018878513052881 * 139621453390868972792235219 := rfl
  have hBridge23 : ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH4) = N3.frac (13425725559243289714701523218882611714339654900) (21878956506148818159952020966064567781241726401771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21878956506148818159952020966064567781241726401771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153152695543041727119664146762451974468692084812397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21878956506148818159952020966064567781241726401771 + (13425725559243289714701523218882611714339654900 : Int) * 7) * (153152695543041727119664146762451974468692084812397 : Int) = (21972936585063521187954931628596746063242103986071 : Int) * 7 * 21878956506148818159952020966064567781241726401771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH4)) = N3.frac (21972936585063521187954931628596746063242103986071) (153152695543041727119664146762451974468692084812397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153152695543041727119664146762451974468692084812397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153152695543041727119664146762451974468692084812397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21972936585063521187954931628596746063242103986071 : Int) * 153152695543041727119664146762451974468692084812397 = (21972936585063521187954931628596746063242103986071 : Int) * 153152695543041727119664146762451974468692084812397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH4)) = q11EdgeS001G012082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P00LogY ^ 2) 3 2 q11EdgeS001G012082P00LogH4 q11EdgeS001G012082P00LogH3 q11EdgeS001G012082P00LogH4_exact hBridge32
theorem q11EdgeS001G012082P00LogH2_exact : hsum (q11EdgeS001G012082P00LogY ^ 2) 2 4 = q11EdgeS001G012082P00LogH2 := by
  have hBridge1 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt2 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge6 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge8 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P00LogH2 = N3.frac (216845841136824854066343449885847920055685139783988035619304212884605185632) (1079969795073169028653922927743859755511100397366328479706369227313126828785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P00LogH3 = N3.frac (21972936585063521187954931628596746063242103986071) (153152695543041727119664146762451974468692084812397) := rfl
  have hInt19 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153152695543041727119664146762451974468692084812397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215993959014633805730784585548771951102220079473265695941273845462625365757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7753921455998100438225 : Int) * (21972936585063521187954931628596746063242103986071 : Int) * (215993959014633805730784585548771951102220079473265695941273845462625365757 : Int) = (170376424438209667111772867415193790693012062144467935606073484395963975 : Int) * 1410317711018878513052881 * 153152695543041727119664146762451974468692084812397 := rfl
  have hBridge23 : ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH3) = N3.frac (170376424438209667111772867415193790693012062144467935606073484395963975) (215993959014633805730784585548771951102220079473265695941273845462625365757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215993959014633805730784585548771951102220079473265695941273845462625365757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1079969795073169028653922927743859755511100397366328479706369227313126828785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 215993959014633805730784585548771951102220079473265695941273845462625365757 + (170376424438209667111772867415193790693012062144467935606073484395963975 : Int) * 5) * (1079969795073169028653922927743859755511100397366328479706369227313126828785 : Int) = (216845841136824854066343449885847920055685139783988035619304212884605185632 : Int) * 5 * 215993959014633805730784585548771951102220079473265695941273845462625365757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH3)) = N3.frac (216845841136824854066343449885847920055685139783988035619304212884605185632) (1079969795073169028653922927743859755511100397366328479706369227313126828785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1079969795073169028653922927743859755511100397366328479706369227313126828785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1079969795073169028653922927743859755511100397366328479706369227313126828785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (216845841136824854066343449885847920055685139783988035619304212884605185632 : Int) * 1079969795073169028653922927743859755511100397366328479706369227313126828785 = (216845841136824854066343449885847920055685139783988035619304212884605185632 : Int) * 1079969795073169028653922927743859755511100397366328479706369227313126828785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH3)) = q11EdgeS001G012082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P00LogY ^ 2) 2 3 q11EdgeS001G012082P00LogH3 q11EdgeS001G012082P00LogH2 q11EdgeS001G012082P00LogH3_exact hBridge32
theorem q11EdgeS001G012082P00LogH1_exact : hsum (q11EdgeS001G012082P00LogY ^ 2) 1 5 = q11EdgeS001G012082P00LogH1 := by
  have hBridge1 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt2 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge6 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge8 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P00LogH1 = N3.frac (305628949243564678229412925816707048054063467543494811439716607366113257899482249827499615311745837) (913860317614271427528180020890826035556456017746892192920458699318774072040440065291447113922787751) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P00LogH2 = N3.frac (216845841136824854066343449885847920055685139783988035619304212884605185632) (1079969795073169028653922927743859755511100397366328479706369227313126828785) := rfl
  have hInt19 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1079969795073169028653922927743859755511100397366328479706369227313126828785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (304620105871423809176060006963608678518818672582297397640152899772924690680146688430482371307595917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7753921455998100438225 : Int) * (216845841136824854066343449885847920055685139783988035619304212884605185632 : Int) * (304620105871423809176060006963608678518818672582297397640152899772924690680146688430482371307595917 : Int) = (336281124046956351117639617699456511748264987065804599854569197729522406445187132339081334716640 : Int) * 1410317711018878513052881 * 1079969795073169028653922927743859755511100397366328479706369227313126828785 := rfl
  have hBridge23 : ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH2) = N3.frac (336281124046956351117639617699456511748264987065804599854569197729522406445187132339081334716640) (304620105871423809176060006963608678518818672582297397640152899772924690680146688430482371307595917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (304620105871423809176060006963608678518818672582297397640152899772924690680146688430482371307595917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (913860317614271427528180020890826035556456017746892192920458699318774072040440065291447113922787751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 304620105871423809176060006963608678518818672582297397640152899772924690680146688430482371307595917 + (336281124046956351117639617699456511748264987065804599854569197729522406445187132339081334716640 : Int) * 3) * (913860317614271427528180020890826035556456017746892192920458699318774072040440065291447113922787751 : Int) = (305628949243564678229412925816707048054063467543494811439716607366113257899482249827499615311745837 : Int) * 3 * 304620105871423809176060006963608678518818672582297397640152899772924690680146688430482371307595917 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH2)) = N3.frac (305628949243564678229412925816707048054063467543494811439716607366113257899482249827499615311745837) (913860317614271427528180020890826035556456017746892192920458699318774072040440065291447113922787751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (913860317614271427528180020890826035556456017746892192920458699318774072040440065291447113922787751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (913860317614271427528180020890826035556456017746892192920458699318774072040440065291447113922787751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305628949243564678229412925816707048054063467543494811439716607366113257899482249827499615311745837 : Int) * 913860317614271427528180020890826035556456017746892192920458699318774072040440065291447113922787751 = (305628949243564678229412925816707048054063467543494811439716607366113257899482249827499615311745837 : Int) * 913860317614271427528180020890826035556456017746892192920458699318774072040440065291447113922787751 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH2)) = q11EdgeS001G012082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P00LogY ^ 2) 1 4 q11EdgeS001G012082P00LogH2 q11EdgeS001G012082P00LogH1 q11EdgeS001G012082P00LogH2_exact hBridge32
theorem q11EdgeS001G012082P00LogH0_exact : hsum (q11EdgeS001G012082P00LogY ^ 2) 0 6 = q11EdgeS001G012082P00LogH0 := by
  have hBridge1 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt2 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge6 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge8 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P00LogH0 = N3.frac (430401071398619471702071233043235981150243111413432523693042108939311137900156849270777430859920541602186236886581573826652) (429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P00LogH1 = N3.frac (305628949243564678229412925816707048054063467543494811439716607366113257899482249827499615311745837) (913860317614271427528180020890826035556456017746892192920458699318774072040440065291447113922787751) := rfl
  have hInt19 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (913860317614271427528180020890826035556456017746892192920458699318774072040440065291447113922787751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7753921455998100438225 : Int) * (305628949243564678229412925816707048054063467543494811439716607366113257899482249827499615311745837 : Int) * (429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877 : Int) = (789940955704610189125821495048798778566084480535469148183574425507303839789557185351191664241142951906635091633173139775 : Int) * 1410317711018878513052881 * 913860317614271427528180020890826035556456017746892192920458699318774072040440065291447113922787751 := rfl
  have hBridge23 : ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH1) = N3.frac (789940955704610189125821495048798778566084480535469148183574425507303839789557185351191664241142951906635091633173139775) (429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877 + (789940955704610189125821495048798778566084480535469148183574425507303839789557185351191664241142951906635091633173139775 : Int) * 1) * (429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877 : Int) = (430401071398619471702071233043235981150243111413432523693042108939311137900156849270777430859920541602186236886581573826652 : Int) * 1 * 429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH1)) = N3.frac (430401071398619471702071233043235981150243111413432523693042108939311137900156849270777430859920541602186236886581573826652) (429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (430401071398619471702071233043235981150243111413432523693042108939311137900156849270777430859920541602186236886581573826652 : Int) * 429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877 = (430401071398619471702071233043235981150243111413432523693042108939311137900156849270777430859920541602186236886581573826652 : Int) * 429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P00LogY ^ 2) * q11EdgeS001G012082P00LogH1)) = q11EdgeS001G012082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P00LogY ^ 2) 0 5 q11EdgeS001G012082P00LogH1 q11EdgeS001G012082P00LogH0 q11EdgeS001G012082P00LogH1_exact hBridge32
theorem q11EdgeS001G012082P00LogP0_exact : (q11EdgeS001G012082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P00LogP0 := by
  have hBridge1 : q11EdgeS001G012082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082P00LogP1_exact : (q11EdgeS001G012082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P00LogP1 := by
  have hBridge1 : q11EdgeS001G012082P00LogP1 = N3.frac (7753921455998100438225) (1410317711018878513052881) := rfl
  have hBridge2 : q11EdgeS001G012082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt4 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge8 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge10 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7753921455998100438225 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1 * 1410317711018878513052881 := rfl
  have hBridge15 : (q11EdgeS001G012082P00LogP0 * (q11EdgeS001G012082P00LogY ^ 2)) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7753921455998100438225 : Int) * 1410317711018878513052881 = (7753921455998100438225 : Int) * 1410317711018878513052881 := rfl
  have hBridge19 : (q11EdgeS001G012082P00LogP0 * (q11EdgeS001G012082P00LogY ^ 2)) = q11EdgeS001G012082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P00LogY ^ 2) 0 q11EdgeS001G012082P00LogP0 q11EdgeS001G012082P00LogP1 q11EdgeS001G012082P00LogP0_exact hBridge19
theorem q11EdgeS001G012082P00LogP2_exact : (q11EdgeS001G012082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P00LogP2 := by
  have hBridge1 : q11EdgeS001G012082P00LogP2 = N3.frac (60123297945787701830391663719534937041150625) (1988996046013528923632001906005869798294702400161) := rfl
  have hBridge2 : q11EdgeS001G012082P00LogP1 = N3.frac (7753921455998100438225) (1410317711018878513052881) := rfl
  have hBridge3 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt4 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge8 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge10 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge9.trans hBridge8
  have hInt11 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1988996046013528923632001906005869798294702400161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7753921455998100438225 : Int) * (7753921455998100438225 : Int) * (1988996046013528923632001906005869798294702400161 : Int) = (60123297945787701830391663719534937041150625 : Int) * 1410317711018878513052881 * 1410317711018878513052881 := rfl
  have hBridge15 : (q11EdgeS001G012082P00LogP1 * (q11EdgeS001G012082P00LogY ^ 2)) = N3.frac (60123297945787701830391663719534937041150625) (1988996046013528923632001906005869798294702400161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1988996046013528923632001906005869798294702400161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1988996046013528923632001906005869798294702400161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60123297945787701830391663719534937041150625 : Int) * 1988996046013528923632001906005869798294702400161 = (60123297945787701830391663719534937041150625 : Int) * 1988996046013528923632001906005869798294702400161 := rfl
  have hBridge19 : (q11EdgeS001G012082P00LogP1 * (q11EdgeS001G012082P00LogY ^ 2)) = q11EdgeS001G012082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P00LogY ^ 2) 1 q11EdgeS001G012082P00LogP1 q11EdgeS001G012082P00LogP2 q11EdgeS001G012082P00LogP1_exact hBridge19
theorem q11EdgeS001G012082P00LogP3_exact : (q11EdgeS001G012082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P00LogP3 := by
  have hBridge1 : q11EdgeS001G012082P00LogP3 = N3.frac (466191329947209778125039639857776605127306703228129598670732640625) (2805116350839400074425773838295739624704156876276177869367192798215913841) := rfl
  have hBridge2 : q11EdgeS001G012082P00LogP2 = N3.frac (60123297945787701830391663719534937041150625) (1988996046013528923632001906005869798294702400161) := rfl
  have hBridge3 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt4 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge8 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge10 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge9.trans hBridge8
  have hInt11 : (1988996046013528923632001906005869798294702400161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2805116350839400074425773838295739624704156876276177869367192798215913841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60123297945787701830391663719534937041150625 : Int) * (7753921455998100438225 : Int) * (2805116350839400074425773838295739624704156876276177869367192798215913841 : Int) = (466191329947209778125039639857776605127306703228129598670732640625 : Int) * 1988996046013528923632001906005869798294702400161 * 1410317711018878513052881 := rfl
  have hBridge15 : (q11EdgeS001G012082P00LogP2 * (q11EdgeS001G012082P00LogY ^ 2)) = N3.frac (466191329947209778125039639857776605127306703228129598670732640625) (2805116350839400074425773838295739624704156876276177869367192798215913841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2805116350839400074425773838295739624704156876276177869367192798215913841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2805116350839400074425773838295739624704156876276177869367192798215913841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (466191329947209778125039639857776605127306703228129598670732640625 : Int) * 2805116350839400074425773838295739624704156876276177869367192798215913841 = (466191329947209778125039639857776605127306703228129598670732640625 : Int) * 2805116350839400074425773838295739624704156876276177869367192798215913841 := rfl
  have hBridge19 : (q11EdgeS001G012082P00LogP2 * (q11EdgeS001G012082P00LogY ^ 2)) = q11EdgeS001G012082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P00LogY ^ 2) 2 q11EdgeS001G012082P00LogP2 q11EdgeS001G012082P00LogP3 q11EdgeS001G012082P00LogP2_exact hBridge19
theorem q11EdgeS001G012082P00LogP4_exact : (q11EdgeS001G012082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P00LogP4 := by
  have hBridge1 : q11EdgeS001G012082P00LogP4 = N3.frac (3614810955877959686706540181881294250481229458777629457059509477291343735464623937890625) (3956105271057452067221558531994917902841800942627238930391596100947073904936969979616654172825921) := rfl
  have hBridge2 : q11EdgeS001G012082P00LogP3 = N3.frac (466191329947209778125039639857776605127306703228129598670732640625) (2805116350839400074425773838295739624704156876276177869367192798215913841) := rfl
  have hBridge3 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt4 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge8 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge10 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge9.trans hBridge8
  have hInt11 : (2805116350839400074425773838295739624704156876276177869367192798215913841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3956105271057452067221558531994917902841800942627238930391596100947073904936969979616654172825921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (466191329947209778125039639857776605127306703228129598670732640625 : Int) * (7753921455998100438225 : Int) * (3956105271057452067221558531994917902841800942627238930391596100947073904936969979616654172825921 : Int) = (3614810955877959686706540181881294250481229458777629457059509477291343735464623937890625 : Int) * 2805116350839400074425773838295739624704156876276177869367192798215913841 * 1410317711018878513052881 := rfl
  have hBridge15 : (q11EdgeS001G012082P00LogP3 * (q11EdgeS001G012082P00LogY ^ 2)) = N3.frac (3614810955877959686706540181881294250481229458777629457059509477291343735464623937890625) (3956105271057452067221558531994917902841800942627238930391596100947073904936969979616654172825921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3956105271057452067221558531994917902841800942627238930391596100947073904936969979616654172825921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3956105271057452067221558531994917902841800942627238930391596100947073904936969979616654172825921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3614810955877959686706540181881294250481229458777629457059509477291343735464623937890625 : Int) * 3956105271057452067221558531994917902841800942627238930391596100947073904936969979616654172825921 = (3614810955877959686706540181881294250481229458777629457059509477291343735464623937890625 : Int) * 3956105271057452067221558531994917902841800942627238930391596100947073904936969979616654172825921 := rfl
  have hBridge19 : (q11EdgeS001G012082P00LogP3 * (q11EdgeS001G012082P00LogY ^ 2)) = q11EdgeS001G012082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P00LogY ^ 2) 3 q11EdgeS001G012082P00LogP3 q11EdgeS001G012082P00LogP4 q11EdgeS001G012082P00LogP3_exact hBridge19
theorem q11EdgeS001G012082P00LogP5_exact : (q11EdgeS001G012082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P00LogP5 := by
  have hBridge1 : q11EdgeS001G012082P00LogP5 = N3.frac (28028960230159114375541242908029651214483840171529387161076463281662950705387022813883054257252832994619140625) (5579365330427465733934355994132301069762039310816844864218942006672777065719055741369171937606225956497137685648680528401) := rfl
  have hBridge2 : q11EdgeS001G012082P00LogP4 = N3.frac (3614810955877959686706540181881294250481229458777629457059509477291343735464623937890625) (3956105271057452067221558531994917902841800942627238930391596100947073904936969979616654172825921) := rfl
  have hBridge3 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt4 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge8 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge10 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge9.trans hBridge8
  have hInt11 : (3956105271057452067221558531994917902841800942627238930391596100947073904936969979616654172825921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5579365330427465733934355994132301069762039310816844864218942006672777065719055741369171937606225956497137685648680528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3614810955877959686706540181881294250481229458777629457059509477291343735464623937890625 : Int) * (7753921455998100438225 : Int) * (5579365330427465733934355994132301069762039310816844864218942006672777065719055741369171937606225956497137685648680528401 : Int) = (28028960230159114375541242908029651214483840171529387161076463281662950705387022813883054257252832994619140625 : Int) * 3956105271057452067221558531994917902841800942627238930391596100947073904936969979616654172825921 * 1410317711018878513052881 := rfl
  have hBridge15 : (q11EdgeS001G012082P00LogP4 * (q11EdgeS001G012082P00LogY ^ 2)) = N3.frac (28028960230159114375541242908029651214483840171529387161076463281662950705387022813883054257252832994619140625) (5579365330427465733934355994132301069762039310816844864218942006672777065719055741369171937606225956497137685648680528401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5579365330427465733934355994132301069762039310816844864218942006672777065719055741369171937606225956497137685648680528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5579365330427465733934355994132301069762039310816844864218942006672777065719055741369171937606225956497137685648680528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28028960230159114375541242908029651214483840171529387161076463281662950705387022813883054257252832994619140625 : Int) * 5579365330427465733934355994132301069762039310816844864218942006672777065719055741369171937606225956497137685648680528401 = (28028960230159114375541242908029651214483840171529387161076463281662950705387022813883054257252832994619140625 : Int) * 5579365330427465733934355994132301069762039310816844864218942006672777065719055741369171937606225956497137685648680528401 := rfl
  have hBridge19 : (q11EdgeS001G012082P00LogP4 * (q11EdgeS001G012082P00LogY ^ 2)) = q11EdgeS001G012082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P00LogY ^ 2) 4 q11EdgeS001G012082P00LogP4 q11EdgeS001G012082P00LogP5 q11EdgeS001G012082P00LogP4_exact hBridge19
theorem q11EdgeS001G012082P00LogP6_exact : (q11EdgeS001G012082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P00LogP6 := by
  have hBridge1 : q11EdgeS001G012082P00LogP6 = N3.frac (217334356117948212509021079541643316096218623305282819613656670029142168217268732980935646605006580184574758542401712699785400390625) (7868677741746552246630502595357265372127687844314356968053217340875943782122175243085320745183699347198506305709108156051602476854053022735373281) := rfl
  have hBridge2 : q11EdgeS001G012082P00LogP5 = N3.frac (28028960230159114375541242908029651214483840171529387161076463281662950705387022813883054257252832994619140625) (5579365330427465733934355994132301069762039310816844864218942006672777065719055741369171937606225956497137685648680528401) := rfl
  have hBridge3 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hInt4 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge8 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge10 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge9.trans hBridge8
  have hInt11 : (5579365330427465733934355994132301069762039310816844864218942006672777065719055741369171937606225956497137685648680528401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7868677741746552246630502595357265372127687844314356968053217340875943782122175243085320745183699347198506305709108156051602476854053022735373281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28028960230159114375541242908029651214483840171529387161076463281662950705387022813883054257252832994619140625 : Int) * (7753921455998100438225 : Int) * (7868677741746552246630502595357265372127687844314356968053217340875943782122175243085320745183699347198506305709108156051602476854053022735373281 : Int) = (217334356117948212509021079541643316096218623305282819613656670029142168217268732980935646605006580184574758542401712699785400390625 : Int) * 5579365330427465733934355994132301069762039310816844864218942006672777065719055741369171937606225956497137685648680528401 * 1410317711018878513052881 := rfl
  have hBridge15 : (q11EdgeS001G012082P00LogP5 * (q11EdgeS001G012082P00LogY ^ 2)) = N3.frac (217334356117948212509021079541643316096218623305282819613656670029142168217268732980935646605006580184574758542401712699785400390625) (7868677741746552246630502595357265372127687844314356968053217340875943782122175243085320745183699347198506305709108156051602476854053022735373281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7868677741746552246630502595357265372127687844314356968053217340875943782122175243085320745183699347198506305709108156051602476854053022735373281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7868677741746552246630502595357265372127687844314356968053217340875943782122175243085320745183699347198506305709108156051602476854053022735373281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (217334356117948212509021079541643316096218623305282819613656670029142168217268732980935646605006580184574758542401712699785400390625 : Int) * 7868677741746552246630502595357265372127687844314356968053217340875943782122175243085320745183699347198506305709108156051602476854053022735373281 = (217334356117948212509021079541643316096218623305282819613656670029142168217268732980935646605006580184574758542401712699785400390625 : Int) * 7868677741746552246630502595357265372127687844314356968053217340875943782122175243085320745183699347198506305709108156051602476854053022735373281 := rfl
  have hBridge19 : (q11EdgeS001G012082P00LogP5 * (q11EdgeS001G012082P00LogY ^ 2)) = q11EdgeS001G012082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P00LogY ^ 2) 5 q11EdgeS001G012082P00LogP5 q11EdgeS001G012082P00LogP6 q11EdgeS001G012082P00LogP5_exact hBridge19
def q11EdgeS001G012082P00LogPositive : QI := ⟨((52737525069 : Rat) / 34359738368), ((843800401105 : Rat) / 549755813888)⟩
theorem q11EdgeS001G012082P00LogPositive_exact : logPos q11EdgeS001G012082P00LogArgument q11EdgeS001G012082P00LogK = q11EdgeS001G012082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082P00LogArgument q11EdgeS001G012082P00LogK q11EdgeS001G012082P00LogDown q11EdgeS001G012082P00LogUp q11EdgeS001G012082P00LogY q11EdgeS001G012082P00LogH0 q11EdgeS001G012082P00LogP6 q11EdgeS001G012082P00LogPositive
    q11EdgeS001G012082P00LogDown_exact q11EdgeS001G012082P00LogUp_exact q11EdgeS001G012082P00LogY_exact q11EdgeS001G012082P00LogH0_exact q11EdgeS001G012082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P00LogDown = N3.frac (637812167753) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G012082P00LogUp = N3.frac (1275624335507) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P00LogY = N3.frac (88056353865) (1187567981641) := rfl
  have hBridge7 : q11EdgeS001G012082P00LogH0 = N3.frac (430401071398619471702071233043235981150243111413432523693042108939311137900156849270777430859920541602186236886581573826652) (429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877) := rfl
  have hBridge8 : q11EdgeS001G012082P00LogP6 = N3.frac (217334356117948212509021079541643316096218623305282819613656670029142168217268732980935646605006580184574758542401712699785400390625) (7868677741746552246630502595357265372127687844314356968053217340875943782122175243085320745183699347198506305709108156051602476854053022735373281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (637812167753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637812167752 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1187567981641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187567981640 rfl
  have hInt15 : (0 : Int) * 1187567981641 ≤ (88056353865 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88056353865 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G012082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88056353865 : Int) * (430401071398619471702071233043235981150243111413432523693042108939311137900156849270777430859920541602186236886581573826652 : Int) * (510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157 : Int) = (37899549046951966672676938350292068400866277149399834620614512583105861368272024558391044655456734457104565332917542935068290680209980 : Int) * 1187567981641 * 429611130442914861512945411548187182371677026932897054544858534513803834060367292085426239195679398650279601794948400686877 := rfl
  have hBridge21 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogH0) = N3.frac (37899549046951966672676938350292068400866277149399834620614512583105861368272024558391044655456734457104565332917542935068290680209980) (510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (37899549046951966672676938350292068400866277149399834620614512583105861368272024558391044655456734457104565332917542935068290680209980 : Int) * (510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157 : Int) = (75799098093903933345353876700584136801732554298799669241229025166211722736544049116782089310913468914209130665835085870136581360419960 : Int) * 1 * 510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogH0)) = N3.frac (75799098093903933345353876700584136801732554298799669241229025166211722736544049116782089310913468914209130665835085870136581360419960) (510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7868677741746552246630502595357265372127687844314356968053217340875943782122175243085320745183699347198506305709108156051602476854053022735373281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9344589743949414897701540010273839775282899031004491142069743634580345644305815513099332898912911905526299421240976888152372813281244167540242332171889934121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88056353865 : Int) * (217334356117948212509021079541643316096218623305282819613656670029142168217268732980935646605006580184574758542401712699785400390625 : Int) * (9344589743949414897701540010273839775282899031004491142069743634580345644305815513099332898912911905526299421240976888152372813281244167540242332171889934121 : Int) = (19137670969343975478438579684863255845780677482173119887805114322703682626933171755169465596243045305386411952756656820474367726357584228515625 : Int) * 1187567981641 * 7868677741746552246630502595357265372127687844314356968053217340875943782122175243085320745183699347198506305709108156051602476854053022735373281 := rfl
  have hBridge31 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogP6) = N3.frac (19137670969343975478438579684863255845780677482173119887805114322703682626933171755169465596243045305386411952756656820474367726357584228515625) (9344589743949414897701540010273839775282899031004491142069743634580345644305815513099332898912911905526299421240976888152372813281244167540242332171889934121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1187567981641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88056353865 : Int) * (88056353865 : Int) * (1410317711018878513052881 : Int) = (7753921455998100438225 : Int) * 1187567981641 * 1187567981641 := rfl
  have hBridge36 : (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) = N3.frac (7753921455998100438225) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G012082P00LogY ^ 2) = (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogY) := pow_two q11EdgeS001G012082P00LogY
  have hBridge38 : (q11EdgeS001G012082P00LogY ^ 2) = N3.frac (7753921455998100438225) (1410317711018878513052881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1410317711018878513052881 - (7753921455998100438225 : Int) * 1) * (1410317711018878513052881 : Int) = (1402563789562880412614656 : Int) * 1 * 1410317711018878513052881 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G012082P00LogY ^ 2)) = N3.frac (1402563789562880412614656) (1410317711018878513052881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9344589743949414897701540010273839775282899031004491142069743634580345644305815513099332898912911905526299421240976888152372813281244167540242332171889934121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1410317711018878513052881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9293213224781430591333619080007548493404312568416328677391293688288990882724497646152479804833645595704382101066522710056700017398569938894326390413009616896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1402563789562880412614656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (19137670969343975478438579684863255845780677482173119887805114322703682626933171755169465596243045305386411952756656820474367726357584228515625 : Int) * 1410317711018878513052881 * (9293213224781430591333619080007548493404312568416328677391293688288990882724497646152479804833645595704382101066522710056700017398569938894326390413009616896 : Int) = (19137670969343975478438579684863255845780677482173119887805114322703682626933171755169465596243045305386411952756656820474367726357584228515625 : Int) * 9344589743949414897701540010273839775282899031004491142069743634580345644305815513099332898912911905526299421240976888152372813281244167540242332171889934121 * (1402563789562880412614656 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogP6) / ((1 : Rat) - (q11EdgeS001G012082P00LogY ^ 2))) = N3.frac (19137670969343975478438579684863255845780677482173119887805114322703682626933171755169465596243045305386411952756656820474367726357584228515625) (9293213224781430591333619080007548493404312568416328677391293688288990882724497646152479804833645595704382101066522710056700017398569938894326390413009616896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9293213224781430591333619080007548493404312568416328677391293688288990882724497646152479804833645595704382101066522710056700017398569938894326390413009616896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4646606612390715295666809540003774246702156284208164338695646844144495441362248823076239902416822797852191050533261355028350008699284969447163195206504808448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (19137670969343975478438579684863255845780677482173119887805114322703682626933171755169465596243045305386411952756656820474367726357584228515625 : Int) * (4646606612390715295666809540003774246702156284208164338695646844144495441362248823076239902416822797852191050533261355028350008699284969447163195206504808448 : Int) = (19137670969343975478438579684863255845780677482173119887805114322703682626933171755169465596243045305386411952756656820474367726357584228515625 : Int) * 1 * 9293213224781430591333619080007548493404312568416328677391293688288990882724497646152479804833645595704382101066522710056700017398569938894326390413009616896 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogP6) / ((1 : Rat) - (q11EdgeS001G012082P00LogY ^ 2)))) = N3.frac (19137670969343975478438579684863255845780677482173119887805114322703682626933171755169465596243045305386411952756656820474367726357584228515625) (4646606612390715295666809540003774246702156284208164338695646844144495441362248823076239902416822797852191050533261355028350008699284969447163195206504808448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G012082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G012082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G012082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G012082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1275624335507 : Int) * 549755813888 - (637812167753 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G012082P00LogUp - q11EdgeS001G012082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1275624335506 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (637812167753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1275624335506 : Int) = (1 : Int) * 1099511627776 * (637812167753 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G012082P00LogUp - q11EdgeS001G012082P00LogDown) / q11EdgeS001G012082P00LogDown) = N3.frac (1) (1275624335506) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4646606612390715295666809540003774246702156284208164338695646844144495441362248823076239902416822797852191050533261355028350008699284969447163195206504808448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((75799098093903933345353876700584136801732554298799669241229025166211722736544049116782089310913468914209130665835085870136581360419960 : Int) * 4646606612390715295666809540003774246702156284208164338695646844144495441362248823076239902416822797852191050533261355028350008699284969447163195206504808448 - (19137670969343975478438579684863255845780677482173119887805114322703682626933171755169465596243045305386411952756656820474367726357584228515625 : Int) * 510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157) * (357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496 : Int) = (53156535134015729482224565503323185171002358090735138843059567858242638599515732296625078718078327756608817091180389325998807926202214314608979531261309763755 : Int) * 510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157 * 4646606612390715295666809540003774246702156284208164338695646844144495441362248823076239902416822797852191050533261355028350008699284969447163195206504808448 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogP6) / ((1 : Rat) - (q11EdgeS001G012082P00LogY ^ 2))))) = N3.frac (53156535134015729482224565503323185171002358090735138843059567858242638599515732296625078718078327756608817091180389325998807926202214314608979531261309763755) (357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G012082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (170606951310198344119236151971955593584092156354917838134558108806193422787138538063464390032813718526181559987574159782973742804453345607486517920923648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((53156535134015729482224565503323185171002358090735138843059567858242638599515732296625078718078327756608817091180389325998807926202214314608979531261309763755 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496) * (170606951310198344119236151971955593584092156354917838134558108806193422787138538063464390032813718526181559987574159782973742804453345607486517920923648000000000000000000000 : Int) = (261858465722412329986694094061264708511648391618261825991565758257757041096426011003153329061519794786706630138367335117588066492487961331936633896886895501194334389637520807 : Int) * 357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogP6) / ((1 : Rat) - (q11EdgeS001G012082P00LogY ^ 2))))) + ((q11EdgeS001G012082P00LogK : Rat) * L2.lo)) = N3.frac (261858465722412329986694094061264708511648391618261825991565758257757041096426011003153329061519794786706630138367335117588066492487961331936633896886895501194334389637520807) (170606951310198344119236151971955593584092156354917838134558108806193422787138538063464390032813718526181559987574159782973742804453345607486517920923648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4646606612390715295666809540003774246702156284208164338695646844144495441362248823076239902416822797852191050533261355028350008699284969447163195206504808448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((75799098093903933345353876700584136801732554298799669241229025166211722736544049116782089310913468914209130665835085870136581360419960 : Int) * 4646606612390715295666809540003774246702156284208164338695646844144495441362248823076239902416822797852191050533261355028350008699284969447163195206504808448 + (19137670969343975478438579684863255845780677482173119887805114322703682626933171755169465596243045305386411952756656820474367726357584228515625 : Int) * 510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157) * (357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496 : Int) = (53156535134018676683553844475546864712273827032135389067391822518705360587121428663749626426528623854310638520157418833439532451352567367238838599232501170005 : Int) * 510192423070600772455731613985292745181599262359028151810671535726431156468477674813022352632794266702837166323940072953455456925625157 * 4646606612390715295666809540003774246702156284208164338695646844144495441362248823076239902416822797852191050533261355028350008699284969447163195206504808448 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogP6) / ((1 : Rat) - (q11EdgeS001G012082P00LogY ^ 2))))) = N3.frac (53156535134018676683553844475546864712273827032135389067391822518705360587121428663749626426528623854310638520157418833439532451352567367238838599232501170005) (357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1275624335506 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((53156535134018676683553844475546864712273827032135389067391822518705360587121428663749626426528623854310638520157418833439532451352567367238838599232501170005 : Int) * 1275624335506 + (1 : Int) * 357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496) * (357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496 : Int) = (53156535134299157934338513431293386938170803488524640960231470483168740738128547693487555446461814756003416871848297218050685751218032367902940583702243950421 : Int) * 357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496 * 1275624335506 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogP6) / ((1 : Rat) - (q11EdgeS001G012082P00LogY ^ 2))))) + ((q11EdgeS001G012082P00LogUp - q11EdgeS001G012082P00LogDown) / q11EdgeS001G012082P00LogDown)) = N3.frac (53156535134299157934338513431293386938170803488524640960231470483168740738128547693487555446461814756003416871848297218050685751218032367902940583702243950421) (357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G012082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (170606951310198344119236151971955593584092156354917838134558108806193422787138538063464390032813718526181559987574159782973742804453345607486517920923648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((53156535134299157934338513431293386938170803488524640960231470483168740738128547693487555446461814756003416871848297218050685751218032367902940583702243950421 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496) * (170606951310198344119236151971955593584092156354917838134558108806193422787138538063464390032813718526181559987574159782973742804453345607486517920923648000000000000000000000 : Int) = (261858465722547479204695233390354050592098990366921953321947168233139921997177098673889989554585282323207723395146099176140386613679911320286704351379762051621229117373899353 : Int) * 357788709154085077766344334580290616996066033884028654079564806999126148984893159376870472486095355434618710891061124337182950669844942647431566030900870250496 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogP6) / ((1 : Rat) - (q11EdgeS001G012082P00LogY ^ 2))))) + ((q11EdgeS001G012082P00LogUp - q11EdgeS001G012082P00LogDown) / q11EdgeS001G012082P00LogDown)) + ((q11EdgeS001G012082P00LogK : Rat) * L2.hi)) = N3.frac (261858465722547479204695233390354050592098990366921953321947168233139921997177098673889989554585282323207723395146099176140386613679911320286704351379762051621229117373899353) (170606951310198344119236151971955593584092156354917838134558108806193422787138538063464390032813718526181559987574159782973742804453345607486517920923648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (170606951310198344119236151971955593584092156354917838134558108806193422787138538063464390032813718526181559987574159782973742804453345607486517920923648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1687600802208 : Int) * 170606951310198344119236151971955593584092156354917838134558108806193422787138538063464390032813718526181559987574159782973742804453345607486517920923648000000000000000000000 ≤ (261858465722412329986694094061264708511648391618261825991565758257757041096426011003153329061519794786706630138367335117588066492487961331936633896886895501194334389637520807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23558521906710510199553473797944353207466301939173440006788540268387073288756070327165182165773543520822184528483819592227518057672656556971938363579172859205929109639135232 rfl
  have hInt114 : (261858465722412329986694094061264708511648391618261825991565758257757041096426011003153329061519794786706630138367335117588066492487961331936633896886895501194334389637520807 : Int) * 1099511627776 < ((1687600802208 : Int)+1) * 170606951310198344119236151971955593584092156354917838134558108806193422787138538063464390032813718526181559987574159782973742804453345607486517920923648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147048429403487833919682678174011240376625854415744398127769568537806349498382467736299207867040175005359375459090340190746224746780689050514579557344475140794070890360864767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogP6) / ((1 : Rat) - (q11EdgeS001G012082P00LogY ^ 2))))) + ((q11EdgeS001G012082P00LogK : Rat) * L2.lo))) = N3.frac (1687600802208) 1099511627776 := root129_rdn_cert (1687600802208 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (170606951310198344119236151971955593584092156354917838134558108806193422787138538063464390032813718526181559987574159782973742804453345607486517920923648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1687600802210 : Int)-1) * 170606951310198344119236151971955593584092156354917838134558108806193422787138538063464390032813718526181559987574159782973742804453345607486517920923648000000000000000000000 < (261858465722547479204695233390354050592098990366921953321947168233139921997177098673889989554585282323207723395146099176140386613679911320286704351379762051621229117373899353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1549707273598350829912380435120937316499445599345022835465899491363156355767432032405753558317087359036640869215330322452300291589512893221253882872534641623840033423228927 rfl
  have hInt118 : (261858465722547479204695233390354050592098990366921953321947168233139921997177098673889989554585282323207723395146099176140386613679911320286704351379762051621229117373899353 : Int) * 1099511627776 ≤ (1687600802210 : Int) * 170606951310198344119236151971955593584092156354917838134558108806193422787138538063464390032813718526181559987574159782973742804453345607486517920923648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169057244036599993289323771536834656267592710755572815299092209314830266431371106031058636474496631167144919118358829460521442512863832714265264038051113358376159966576771072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogP6) / ((1 : Rat) - (q11EdgeS001G012082P00LogY ^ 2))))) + ((q11EdgeS001G012082P00LogUp - q11EdgeS001G012082P00LogDown) / q11EdgeS001G012082P00LogDown)) + ((q11EdgeS001G012082P00LogK : Rat) * L2.hi))) = N3.frac (1687600802210) 1099511627776 := root129_rup_cert (1687600802210 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G012082P00LogPositive.lo = N3.frac (52737525069) (34359738368) := rfl
  have hBridge121 : q11EdgeS001G012082P00LogPositive.hi = N3.frac (843800401105) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1687600802208 : Int) * 34359738368 = (52737525069 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogP6) / ((1 : Rat) - (q11EdgeS001G012082P00LogY ^ 2))))) + ((q11EdgeS001G012082P00LogK : Rat) * L2.lo))) = q11EdgeS001G012082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1687600802210 : Int) * 549755813888 = (843800401105 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082P00LogY * q11EdgeS001G012082P00LogP6) / ((1 : Rat) - (q11EdgeS001G012082P00LogY ^ 2))))) + ((q11EdgeS001G012082P00LogUp - q11EdgeS001G012082P00LogDown) / q11EdgeS001G012082P00LogDown)) + ((q11EdgeS001G012082P00LogK : Rat) * L2.hi))) = q11EdgeS001G012082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G012082P00LogValue : QI := ⟨((52737525069 : Rat) / 34359738368), ((843800401105 : Rat) / 549755813888)⟩
theorem q11EdgeS001G012082P00LogValue_exact : logI q11EdgeS001G012082P00LogArgument = q11EdgeS001G012082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082P00LogArgument q11EdgeS001G012082P00LogK q11EdgeS001G012082P00LogPositive q11EdgeS001G012082P00LogValue q11EdgeS001G012082P00LogK_exact q11EdgeS001G012082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P00LogArgument = N3.frac (116394298456099466548599498706402661724653841) (25081225129749536167070217430032246025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt7 : (0 : Int) * 25081225129749536167070217430032246025000000 < (116394298456099466548599498706402661724653841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116394298456099466548599498706402661724653840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P00LogPositive.lo = N3.frac (52737525069) (34359738368) := rfl
  have hBridge10 : q11EdgeS001G012082P00LogPositive.hi = N3.frac (843800401105) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G012082P00LogValue.lo = N3.frac (52737525069) (34359738368) := rfl
  have hBridge12 : q11EdgeS001G012082P00LogValue.hi = N3.frac (843800401105) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (52737525069 : Int) * 34359738368 = (52737525069 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS001G012082P00LogPositive.lo = q11EdgeS001G012082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (843800401105 : Int) * 549755813888 = (843800401105 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G012082P00LogPositive.hi = q11EdgeS001G012082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082P00AtanMagnitude : Rat := ((3592917335451693032157 : Rat) / 153768816950000000000)
def q11EdgeS001G012082P00AtanReduced : Rat := ((153768816950000000000 : Rat) / 3592917335451693032157)
def q11EdgeS001G012082P00AtanRatio : Rat := ((153768816950000000000 : Rat) / 3592917335451693032157)
def q11EdgeS001G012082P00AtanDown : Rat := ((47056635719 : Rat) / 1099511627776)
def q11EdgeS001G012082P00AtanUp : Rat := ((5882079465 : Rat) / 137438953472)
def q11EdgeS001G012082P00AtanIndex : Nat := 0
theorem q11EdgeS001G012082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082P00AtanArgument = q11EdgeS001G012082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082P00AtanArgument = N3.frac (3592917335451693032157) (153768816950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (153768816950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153768816949999999999 rfl
  have hInt5 : (0 : Int) * 153768816950000000000 ≤ (3592917335451693032157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3592917335451693032157 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082P00AtanMagnitude = N3.frac (3592917335451693032157) (153768816950000000000) := rfl
  have hInt8 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3592917335451693032157 : Int) * 153768816950000000000 = (3592917335451693032157 : Int) * 153768816950000000000 := rfl
  have hBridge11 : q11EdgeS001G012082P00AtanArgument = q11EdgeS001G012082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082P00AtanMagnitude = q11EdgeS001G012082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G012082P00AtanMagnitude = N3.frac (3592917335451693032157) (153768816950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (153768816950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153768816949999999999 rfl
  have hInt5 : (1 : Int) * 153768816950000000000 < (3592917335451693032157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3439148518501693032156 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (153768816950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3592917335451693032157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3592917335451693032157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 153768816950000000000 * (3592917335451693032157 : Int) = (153768816950000000000 : Int) * 1 * (3592917335451693032157 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082P00AtanMagnitude) = N3.frac (153768816950000000000) (3592917335451693032157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082P00AtanReduced = N3.frac (153768816950000000000) (3592917335451693032157) := rfl
  have hInt14 : (3592917335451693032157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3592917335451693032157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (153768816950000000000 : Int) * 3592917335451693032157 = (153768816950000000000 : Int) * 3592917335451693032157 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082P00AtanMagnitude) = q11EdgeS001G012082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082P00AtanIndex_exact : atIdx q11EdgeS001G012082P00AtanReduced = q11EdgeS001G012082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G012082P00AtanReduced = N3.frac (153768816950000000000) (3592917335451693032157) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3592917335451693032157 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3592917335451693032156 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (153768816950000000000 : Int) * 8 < (1 : Int) * 3592917335451693032157 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2362766799851693032156 rfl
  have hBridge13 : q11EdgeS001G012082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082P00AtanIndex]
theorem q11EdgeS001G012082P00AtanRatio_exact : (q11EdgeS001G012082P00AtanReduced - (q11EdgeS001G012082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082P00AtanReduced * ((q11EdgeS001G012082P00AtanIndex : Rat) / 4)) = q11EdgeS001G012082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G012082P00AtanReduced = N3.frac (153768816950000000000) (3592917335451693032157) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3592917335451693032157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3592917335451693032157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((153768816950000000000 : Int) * 1 - (0 : Int) * 3592917335451693032157) * (3592917335451693032157 : Int) = (153768816950000000000 : Int) * 3592917335451693032157 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082P00AtanReduced - ((q11EdgeS001G012082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (153768816950000000000) (3592917335451693032157) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3592917335451693032157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (153768816950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3592917335451693032157 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082P00AtanReduced * ((q11EdgeS001G012082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082P00AtanReduced * ((q11EdgeS001G012082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3592917335451693032157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3592917335451693032157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (153768816950000000000 : Int) * 1 * (3592917335451693032157 : Int) = (153768816950000000000 : Int) * 3592917335451693032157 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P00AtanReduced - ((q11EdgeS001G012082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P00AtanReduced * ((q11EdgeS001G012082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (153768816950000000000) (3592917335451693032157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082P00AtanRatio = N3.frac (153768816950000000000) (3592917335451693032157) := rfl
  have hInt35 : (3592917335451693032157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3592917335451693032157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (153768816950000000000 : Int) * 3592917335451693032157 = (153768816950000000000 : Int) * 3592917335451693032157 := rfl
  have hBridge38 : ((q11EdgeS001G012082P00AtanReduced - ((q11EdgeS001G012082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P00AtanReduced * ((q11EdgeS001G012082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082P00AtanDown_exact : rdn q11EdgeS001G012082P00AtanRatio = q11EdgeS001G012082P00AtanDown := by
  have hBridge1 : q11EdgeS001G012082P00AtanRatio = N3.frac (153768816950000000000) (3592917335451693032157) := rfl
  have hInt2 : 0 < (3592917335451693032157 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47056635719 : Int) * 3592917335451693032157 ≤ (153768816950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3053836267177498184117 rfl
  have hInt4 : (153768816950000000000 : Int) * 1099511627776 < ((47056635719 : Int)+1) * 3592917335451693032157 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 539081068274194848039 rfl
  have hBridge5 : (rdn q11EdgeS001G012082P00AtanRatio) = N3.frac (47056635719) 1099511627776 := root129_rdn_cert (47056635719 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47056635719 : Int) * 1099511627776 = (47056635719 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082P00AtanRatio) = q11EdgeS001G012082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082P00AtanUp_exact : rup q11EdgeS001G012082P00AtanRatio = q11EdgeS001G012082P00AtanUp := by
  have hBridge1 : q11EdgeS001G012082P00AtanRatio = N3.frac (153768816950000000000) (3592917335451693032157) := rfl
  have hInt2 : 0 < (3592917335451693032157 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47056635720 : Int)-1) * 3592917335451693032157 < (153768816950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3053836267177498184116 rfl
  have hInt4 : (153768816950000000000 : Int) * 1099511627776 ≤ (47056635720 : Int) * 3592917335451693032157 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 539081068274194848040 rfl
  have hBridge5 : (rup q11EdgeS001G012082P00AtanRatio) = N3.frac (47056635720) 1099511627776 := root129_rup_cert (47056635720 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P00AtanUp = N3.frac (5882079465) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47056635720 : Int) * 137438953472 = (5882079465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082P00AtanRatio) = q11EdgeS001G012082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082P00AtanH0 : Rat := ((8942038934769076998021156350035726378467326375814462138576385457222973677885712807964031782677841869408021621695813747553013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G012082P00AtanH1 : Rat := ((2464357291332264652682566156090737919646530968379420279422402648497692473282251033718912669738570107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G012082P00AtanH2 : Rat := ((1222825354589556052082592062123318906550960560836913856135009456504020399893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G012082P00AtanH3 : Rat := ((144482845307946473057726672627293013086752813994975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G012082P00AtanH4 : Rat := ((13278255073074204921945287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G012082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P00AtanP1 : Rat := ((2214326965190666646961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G012082P00AtanP2 : Rat := ((4903243908770507820420108976993350610535521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G012082P00AtanP3 : Rat := ((10857385204097420538816845042159671387629555292727234989657201681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G012082P00AtanP4 : Rat := ((24041800828895088017676196985606063979460392941101322229137290513324284324322402741441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G012082P00AtanP5 : Rat := ((53236407867165714104538416538652513115501998038368868105315913342685875886577997529736295245610589711410801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G012082P00AtanP6 : Rat := ((117882813470153586249440932814793709070709456096586130938401278265642062716978098814985697834949386992551401939937547067509225761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G012082P00AtanH6_exact : hsum (-q11EdgeS001G012082P00AtanDown ^ 2) 6 0 = q11EdgeS001G012082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47056635719 : Int) * (47056635719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00AtanDown ^ 2) = (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) := pow_two q11EdgeS001G012082P00AtanDown
  have hBridge8 : (q11EdgeS001G012082P00AtanDown ^ 2) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P00AtanDown ^ 2)) = N3.frac (-2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082P00AtanH5_exact : hsum (-q11EdgeS001G012082P00AtanDown ^ 2) 5 1 = q11EdgeS001G012082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47056635719 : Int) * (47056635719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00AtanDown ^ 2) = (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) := pow_two q11EdgeS001G012082P00AtanDown
  have hBridge8 : (q11EdgeS001G012082P00AtanDown ^ 2) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P00AtanDown ^ 2)) = N3.frac (-2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2214326965190666646961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH6)) = q11EdgeS001G012082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P00AtanDown ^ 2) 5 0 q11EdgeS001G012082P00AtanH6 q11EdgeS001G012082P00AtanH5 q11EdgeS001G012082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2d91d504dda7d567 : q11EdgeS001G012082P00AtanH4 = N3.frac (13278255073074204921945287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanH4_exact : hsum (-q11EdgeS001G012082P00AtanDown ^ 2) 4 2 = q11EdgeS001G012082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47056635719 : Int) * (47056635719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00AtanDown ^ 2) = (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) := pow_two q11EdgeS001G012082P00AtanDown
  have hBridge8 : (q11EdgeS001G012082P00AtanDown ^ 2) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P00AtanDown ^ 2)) = N3.frac (-2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P00AtanH4 = N3.frac (13278255073074204921945287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2d91d504dda7d567
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2214326965190666646961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2214326965190666646961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH5) = N3.frac (-2214326965190666646961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2214326965190666646961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278255073074204921945287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH5)) = N3.frac (13278255073074204921945287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278255073074204921945287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278255073074204921945287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH5)) = q11EdgeS001G012082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P00AtanDown ^ 2) 4 1 q11EdgeS001G012082P00AtanH5 q11EdgeS001G012082P00AtanH4 q11EdgeS001G012082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6356512ed53bd0f6 : q11EdgeS001G012082P00AtanH3 = N3.frac (144482845307946473057726672627293013086752813994975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanH3_exact : hsum (-q11EdgeS001G012082P00AtanDown ^ 2) 3 3 = q11EdgeS001G012082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47056635719 : Int) * (47056635719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00AtanDown ^ 2) = (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) := pow_two q11EdgeS001G012082P00AtanDown
  have hBridge8 : (q11EdgeS001G012082P00AtanDown ^ 2) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P00AtanDown ^ 2)) = N3.frac (-2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P00AtanH3 = N3.frac (144482845307946473057726672627293013086752813994975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6356512ed53bd0f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P00AtanH4 = N3.frac (13278255073074204921945287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2d91d504dda7d567
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2214326965190666646961 : Int) * (13278255073074204921945287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-29402398258987977776875115945572265597786822807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH4) = N3.frac (-29402398258987977776875115945572265597786822807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-29402398258987977776875115945572265597786822807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144482845307946473057726672627293013086752813994975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH4)) = N3.frac (144482845307946473057726672627293013086752813994975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144482845307946473057726672627293013086752813994975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144482845307946473057726672627293013086752813994975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH4)) = q11EdgeS001G012082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P00AtanDown ^ 2) 3 2 q11EdgeS001G012082P00AtanH4 q11EdgeS001G012082P00AtanH3 q11EdgeS001G012082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f621a53ce36bba71 : q11EdgeS001G012082P00AtanH2 = N3.frac (1222825354589556052082592062123318906550960560836913856135009456504020399893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanH2_exact : hsum (-q11EdgeS001G012082P00AtanDown ^ 2) 2 4 = q11EdgeS001G012082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47056635719 : Int) * (47056635719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00AtanDown ^ 2) = (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) := pow_two q11EdgeS001G012082P00AtanDown
  have hBridge8 : (q11EdgeS001G012082P00AtanDown ^ 2) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P00AtanDown ^ 2)) = N3.frac (-2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P00AtanH2 = N3.frac (1222825354589556052082592062123318906550960560836913856135009456504020399893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f621a53ce36bba71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P00AtanH3 = N3.frac (144482845307946473057726672627293013086752813994975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6356512ed53bd0f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2214326965190666646961 : Int) * (144482845307946473057726672627293013086752813994975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-319932260372857663726621178304724983497155939578016368652728198353020975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH3) = N3.frac (-319932260372857663726621178304724983497155939578016368652728198353020975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-319932260372857663726621178304724983497155939578016368652728198353020975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222825354589556052082592062123318906550960560836913856135009456504020399893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH3)) = N3.frac (1222825354589556052082592062123318906550960560836913856135009456504020399893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222825354589556052082592062123318906550960560836913856135009456504020399893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222825354589556052082592062123318906550960560836913856135009456504020399893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH3)) = q11EdgeS001G012082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P00AtanDown ^ 2) 2 3 q11EdgeS001G012082P00AtanH3 q11EdgeS001G012082P00AtanH2 q11EdgeS001G012082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5de5f2fabad8bd0d : q11EdgeS001G012082P00AtanH1 = N3.frac (2464357291332264652682566156090737919646530968379420279422402648497692473282251033718912669738570107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanH1_exact : hsum (-q11EdgeS001G012082P00AtanDown ^ 2) 1 5 = q11EdgeS001G012082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47056635719 : Int) * (47056635719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00AtanDown ^ 2) = (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) := pow_two q11EdgeS001G012082P00AtanDown
  have hBridge8 : (q11EdgeS001G012082P00AtanDown ^ 2) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P00AtanDown ^ 2)) = N3.frac (-2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P00AtanH1 = N3.frac (2464357291332264652682566156090737919646530968379420279422402648497692473282251033718912669738570107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5de5f2fabad8bd0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P00AtanH2 = N3.frac (1222825354589556052082592062123318906550960560836913856135009456504020399893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f621a53ce36bba71
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2214326965190666646961 : Int) * (1222825354589556052082592062123318906550960560836913856135009456504020399893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2707735156386492483683914535094772719592754942513669866430408536971309994388801557608540673175173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH2) = N3.frac (-2707735156386492483683914535094772719592754942513669866430408536971309994388801557608540673175173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2707735156386492483683914535094772719592754942513669866430408536971309994388801557608540673175173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464357291332264652682566156090737919646530968379420279422402648497692473282251033718912669738570107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH2)) = N3.frac (2464357291332264652682566156090737919646530968379420279422402648497692473282251033718912669738570107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464357291332264652682566156090737919646530968379420279422402648497692473282251033718912669738570107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464357291332264652682566156090737919646530968379420279422402648497692473282251033718912669738570107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH2)) = q11EdgeS001G012082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P00AtanDown ^ 2) 1 4 q11EdgeS001G012082P00AtanH2 q11EdgeS001G012082P00AtanH1 q11EdgeS001G012082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d77fc9e4c7b6c7c3 : q11EdgeS001G012082P00AtanH0 = N3.frac (8942038934769076998021156350035726378467326375814462138576385457222973677885712807964031782677841869408021621695813747553013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanH0_exact : hsum (-q11EdgeS001G012082P00AtanDown ^ 2) 0 6 = q11EdgeS001G012082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47056635719 : Int) * (47056635719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P00AtanDown ^ 2) = (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) := pow_two q11EdgeS001G012082P00AtanDown
  have hBridge8 : (q11EdgeS001G012082P00AtanDown ^ 2) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P00AtanDown ^ 2)) = N3.frac (-2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P00AtanH0 = N3.frac (8942038934769076998021156350035726378467326375814462138576385457222973677885712807964031782677841869408021621695813747553013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d77fc9e4c7b6c7c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P00AtanH1 = N3.frac (2464357291332264652682566156090737919646530968379420279422402648497692473282251033718912669738570107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5de5f2fabad8bd0d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2214326965190666646961 : Int) * (2464357291332264652682566156090737919646530968379420279422402648497692473282251033718912669738570107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5456892802061265136603580954709766085104196338797333381849213190370332402641931427689366437835716517382869189756316994827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH1) = N3.frac (-5456892802061265136603580954709766085104196338797333381849213190370332402641931427689366437835716517382869189756316994827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5456892802061265136603580954709766085104196338797333381849213190370332402641931427689366437835716517382869189756316994827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942038934769076998021156350035726378467326375814462138576385457222973677885712807964031782677841869408021621695813747553013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH1)) = N3.frac (8942038934769076998021156350035726378467326375814462138576385457222973677885712807964031782677841869408021621695813747553013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942038934769076998021156350035726378467326375814462138576385457222973677885712807964031782677841869408021621695813747553013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942038934769076998021156350035726378467326375814462138576385457222973677885712807964031782677841869408021621695813747553013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P00AtanDown ^ 2)) * q11EdgeS001G012082P00AtanH1)) = q11EdgeS001G012082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P00AtanDown ^ 2) 0 5 q11EdgeS001G012082P00AtanH1 q11EdgeS001G012082P00AtanH0 q11EdgeS001G012082P00AtanH1_exact hBridge33
theorem q11EdgeS001G012082P00AtanP0_exact : (q11EdgeS001G012082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G012082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0beb4f0c00543658 : q11EdgeS001G012082P00AtanP1 = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanP1_exact : (q11EdgeS001G012082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G012082P00AtanP1 = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0beb4f0c00543658
  have hBridge2 : q11EdgeS001G012082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47056635719 : Int) * (47056635719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P00AtanDown ^ 2) = (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) := pow_two q11EdgeS001G012082P00AtanDown
  have hBridge10 : (q11EdgeS001G012082P00AtanDown ^ 2) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2214326965190666646961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P00AtanP0 * (q11EdgeS001G012082P00AtanDown ^ 2)) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2214326965190666646961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2214326965190666646961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P00AtanP0 * (q11EdgeS001G012082P00AtanDown ^ 2)) = q11EdgeS001G012082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P00AtanDown ^ 2) 0 q11EdgeS001G012082P00AtanP0 q11EdgeS001G012082P00AtanP1 q11EdgeS001G012082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_af796ceb3f6d60a6 : q11EdgeS001G012082P00AtanP2 = N3.frac (4903243908770507820420108976993350610535521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanP2_exact : (q11EdgeS001G012082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G012082P00AtanP2 = N3.frac (4903243908770507820420108976993350610535521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af796ceb3f6d60a6
  have hBridge2 : q11EdgeS001G012082P00AtanP1 = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0beb4f0c00543658
  have hBridge3 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47056635719 : Int) * (47056635719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P00AtanDown ^ 2) = (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) := pow_two q11EdgeS001G012082P00AtanDown
  have hBridge10 : (q11EdgeS001G012082P00AtanDown ^ 2) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2214326965190666646961 : Int) * (2214326965190666646961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4903243908770507820420108976993350610535521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P00AtanP1 * (q11EdgeS001G012082P00AtanDown ^ 2)) = N3.frac (4903243908770507820420108976993350610535521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4903243908770507820420108976993350610535521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4903243908770507820420108976993350610535521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P00AtanP1 * (q11EdgeS001G012082P00AtanDown ^ 2)) = q11EdgeS001G012082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P00AtanDown ^ 2) 1 q11EdgeS001G012082P00AtanP1 q11EdgeS001G012082P00AtanP2 q11EdgeS001G012082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0119db48d5fdb45b : q11EdgeS001G012082P00AtanP3 = N3.frac (10857385204097420538816845042159671387629555292727234989657201681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanP3_exact : (q11EdgeS001G012082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G012082P00AtanP3 = N3.frac (10857385204097420538816845042159671387629555292727234989657201681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0119db48d5fdb45b
  have hBridge2 : q11EdgeS001G012082P00AtanP2 = N3.frac (4903243908770507820420108976993350610535521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af796ceb3f6d60a6
  have hBridge3 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47056635719 : Int) * (47056635719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P00AtanDown ^ 2) = (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) := pow_two q11EdgeS001G012082P00AtanDown
  have hBridge10 : (q11EdgeS001G012082P00AtanDown ^ 2) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4903243908770507820420108976993350610535521 : Int) * (2214326965190666646961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10857385204097420538816845042159671387629555292727234989657201681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P00AtanP2 * (q11EdgeS001G012082P00AtanDown ^ 2)) = N3.frac (10857385204097420538816845042159671387629555292727234989657201681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10857385204097420538816845042159671387629555292727234989657201681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10857385204097420538816845042159671387629555292727234989657201681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P00AtanP2 * (q11EdgeS001G012082P00AtanDown ^ 2)) = q11EdgeS001G012082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P00AtanDown ^ 2) 2 q11EdgeS001G012082P00AtanP2 q11EdgeS001G012082P00AtanP3 q11EdgeS001G012082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f95f00c3fefaf042 : q11EdgeS001G012082P00AtanP4 = N3.frac (24041800828895088017676196985606063979460392941101322229137290513324284324322402741441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanP4_exact : (q11EdgeS001G012082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G012082P00AtanP4 = N3.frac (24041800828895088017676196985606063979460392941101322229137290513324284324322402741441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f95f00c3fefaf042
  have hBridge2 : q11EdgeS001G012082P00AtanP3 = N3.frac (10857385204097420538816845042159671387629555292727234989657201681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0119db48d5fdb45b
  have hBridge3 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47056635719 : Int) * (47056635719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P00AtanDown ^ 2) = (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) := pow_two q11EdgeS001G012082P00AtanDown
  have hBridge10 : (q11EdgeS001G012082P00AtanDown ^ 2) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10857385204097420538816845042159671387629555292727234989657201681 : Int) * (2214326965190666646961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24041800828895088017676196985606063979460392941101322229137290513324284324322402741441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P00AtanP3 * (q11EdgeS001G012082P00AtanDown ^ 2)) = N3.frac (24041800828895088017676196985606063979460392941101322229137290513324284324322402741441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24041800828895088017676196985606063979460392941101322229137290513324284324322402741441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24041800828895088017676196985606063979460392941101322229137290513324284324322402741441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P00AtanP3 * (q11EdgeS001G012082P00AtanDown ^ 2)) = q11EdgeS001G012082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P00AtanDown ^ 2) 3 q11EdgeS001G012082P00AtanP3 q11EdgeS001G012082P00AtanP4 q11EdgeS001G012082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_374b5621ce82338c : q11EdgeS001G012082P00AtanP5 = N3.frac (53236407867165714104538416538652513115501998038368868105315913342685875886577997529736295245610589711410801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanP5_exact : (q11EdgeS001G012082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G012082P00AtanP5 = N3.frac (53236407867165714104538416538652513115501998038368868105315913342685875886577997529736295245610589711410801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_374b5621ce82338c
  have hBridge2 : q11EdgeS001G012082P00AtanP4 = N3.frac (24041800828895088017676196985606063979460392941101322229137290513324284324322402741441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f95f00c3fefaf042
  have hBridge3 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47056635719 : Int) * (47056635719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P00AtanDown ^ 2) = (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) := pow_two q11EdgeS001G012082P00AtanDown
  have hBridge10 : (q11EdgeS001G012082P00AtanDown ^ 2) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24041800828895088017676196985606063979460392941101322229137290513324284324322402741441 : Int) * (2214326965190666646961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (53236407867165714104538416538652513115501998038368868105315913342685875886577997529736295245610589711410801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P00AtanP4 * (q11EdgeS001G012082P00AtanDown ^ 2)) = N3.frac (53236407867165714104538416538652513115501998038368868105315913342685875886577997529736295245610589711410801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53236407867165714104538416538652513115501998038368868105315913342685875886577997529736295245610589711410801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (53236407867165714104538416538652513115501998038368868105315913342685875886577997529736295245610589711410801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P00AtanP4 * (q11EdgeS001G012082P00AtanDown ^ 2)) = q11EdgeS001G012082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P00AtanDown ^ 2) 4 q11EdgeS001G012082P00AtanP4 q11EdgeS001G012082P00AtanP5 q11EdgeS001G012082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_873e14a0e2602b16 : q11EdgeS001G012082P00AtanP6 = N3.frac (117882813470153586249440932814793709070709456096586130938401278265642062716978098814985697834949386992551401939937547067509225761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanP6_exact : (q11EdgeS001G012082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G012082P00AtanP6 = N3.frac (117882813470153586249440932814793709070709456096586130938401278265642062716978098814985697834949386992551401939937547067509225761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_873e14a0e2602b16
  have hBridge2 : q11EdgeS001G012082P00AtanP5 = N3.frac (53236407867165714104538416538652513115501998038368868105315913342685875886577997529736295245610589711410801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_374b5621ce82338c
  have hBridge3 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47056635719 : Int) * (47056635719 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2214326965190666646961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P00AtanDown ^ 2) = (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanDown) := pow_two q11EdgeS001G012082P00AtanDown
  have hBridge10 : (q11EdgeS001G012082P00AtanDown ^ 2) = N3.frac (2214326965190666646961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53236407867165714104538416538652513115501998038368868105315913342685875886577997529736295245610589711410801 : Int) * (2214326965190666646961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (117882813470153586249440932814793709070709456096586130938401278265642062716978098814985697834949386992551401939937547067509225761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P00AtanP5 * (q11EdgeS001G012082P00AtanDown ^ 2)) = N3.frac (117882813470153586249440932814793709070709456096586130938401278265642062716978098814985697834949386992551401939937547067509225761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (117882813470153586249440932814793709070709456096586130938401278265642062716978098814985697834949386992551401939937547067509225761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (117882813470153586249440932814793709070709456096586130938401278265642062716978098814985697834949386992551401939937547067509225761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P00AtanP5 * (q11EdgeS001G012082P00AtanDown ^ 2)) = q11EdgeS001G012082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P00AtanDown ^ 2) 5 q11EdgeS001G012082P00AtanP5 q11EdgeS001G012082P00AtanP6 q11EdgeS001G012082P00AtanP5_exact hBridge19
def q11EdgeS001G012082P00AtanSeries : QI := ⟨((6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001 : Rat) / (45045 * 2 ^ 520)), ((6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G012082P00AtanShifted : QI := ⟨((6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001 : Rat) / (45045 * 2 ^ 520)), ((6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G012082P00AtanPositive : QI := ⟨((4506141074829077067420933720643783361247910996982431492638055107827431449227792038484529283721771752830392148713579568002041552009366030365618066440753117594913433683978030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4506141074831759165860415920708733129171183345750493587704080980344402694043205170633906038299230229701448933202055921998793779303614777372147558212899252975489252561406718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G012082P00AtanValue : QI := ⟨((105005055583 : Rat) / 68719476736), ((840040444665 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_40dd7304386ddac8 : q11EdgeS001G012082P00AtanSeries.lo = N3.frac (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2faae406e4a03a7 : q11EdgeS001G012082P00AtanSeries.hi = N3.frac (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanSeries_exact : atser q11EdgeS001G012082P00AtanRatio = q11EdgeS001G012082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082P00AtanRatio q11EdgeS001G012082P00AtanDown q11EdgeS001G012082P00AtanUp q11EdgeS001G012082P00AtanH0 q11EdgeS001G012082P00AtanP6 q11EdgeS001G012082P00AtanSeries
    q11EdgeS001G012082P00AtanDown_exact q11EdgeS001G012082P00AtanUp_exact q11EdgeS001G012082P00AtanH0_exact q11EdgeS001G012082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P00AtanDown = N3.frac (47056635719) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082P00AtanUp = N3.frac (5882079465) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G012082P00AtanH0 = N3.frac (8942038934769076998021156350035726378467326375814462138576385457222973677885712807964031782677841869408021621695813747553013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d77fc9e4c7b6c7c3
  have hBridge7 : q11EdgeS001G012082P00AtanP6 = N3.frac (117882813470153586249440932814793709070709456096586130938401278265642062716978098814985697834949386992551401939937547067509225761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_873e14a0e2602b16
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47056635719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47056635719 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (47056635719 : Int) * (8942038934769076998021156350035726378467326375814462138576385457222973677885712807964031782677841869408021621695813747553013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (420782268738543259681743638218774828827096102810581636786906667716270729718193633719016045652009379181819243628615534545874360381871347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanH0) = N3.frac (420782268738543259681743638218774828827096102810581636786906667716270729718193633719016045652009379181819243628615534545874360381871347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47056635719 : Int) * (117882813470153586249440932814793709070709456096586130938401278265642062716978098814985697834949386992551401939937547067509225761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5547168610995843587121389442873300861873240888425677243075984579590270658916589792437967561214220290510848287470391069966198337307107557159 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanP6) = N3.frac (5547168610995843587121389442873300861873240888425677243075984579590270658916589792437967561214220290510848287470391069966198337307107557159) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5547168610995843587121389442873300861873240888425677243075984579590270658916589792437967561214220290510848287470391069966198337307107557159 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5547168610995843587121389442873300861873240888425677243075984579590270658916589792437967561214220290510848287470391069966198337307107557159 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanP6) / (13 : Rat)) = N3.frac (5547168610995843587121389442873300861873240888425677243075984579590270658916589792437967561214220290510848287470391069966198337307107557159) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((420782268738543259681743638218774828827096102810581636786906667716270729718193633719016045652009379181819243628615534545874360381871347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5547168610995843587121389442873300861873240888425677243075984579590270658916589792437967561214220290510848287470391069966198337307107557159 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanH0) - ((q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanP6) / (13 : Rat))) = N3.frac (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((420782268738543259681743638218774828827096102810581636786906667716270729718193633719016045652009379181819243628615534545874360381871347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5547168610995843587121389442873300861873240888425677243075984579590270658916589792437967561214220290510848287470391069966198337307107557159 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6613029138482605372585721796374507386321860168179888379078985146977373360143389103584390649403224731518377512659833204265205214982065229838602425441902543963871 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanH0) + ((q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanP6) / (13 : Rat))) = N3.frac (6613029138482605372585721796374507386321860168179888379078985146977373360143389103584390649403224731518377512659833204265205214982065229838602425441902543963871) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5882079465 : Int) * 1099511627776 - (47056635719 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G012082P00AtanUp - q11EdgeS001G012082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6613029138482605372585721796374507386321860168179888379078985146977373360143389103584390649403224731518377512659833204265205214982065229838602425441902543963871 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanH0) + ((q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P00AtanUp - q11EdgeS001G012082P00AtanDown)) = N3.frac (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082P00AtanSeries.lo = N3.frac (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40dd7304386ddac8
  have hBridge52 : q11EdgeS001G012082P00AtanSeries.hi = N3.frac (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2faae406e4a03a7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanH0) - ((q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanP6) / (13 : Rat))) = q11EdgeS001G012082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanH0) + ((q11EdgeS001G012082P00AtanDown * q11EdgeS001G012082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P00AtanUp - q11EdgeS001G012082P00AtanDown)) = q11EdgeS001G012082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_617ce62217acae7f : q11EdgeS001G012082P00AtanShifted.lo = N3.frac (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e5ff70716646b244 : q11EdgeS001G012082P00AtanShifted.hi = N3.frac (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanShifted_exact : atanS q11EdgeS001G012082P00AtanReduced = q11EdgeS001G012082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082P00AtanReduced q11EdgeS001G012082P00AtanRatio q11EdgeS001G012082P00AtanIndex q11EdgeS001G012082P00AtanSeries q11EdgeS001G012082P00AtanShifted
    q11EdgeS001G012082P00AtanIndex_exact q11EdgeS001G012082P00AtanRatio_exact q11EdgeS001G012082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P00AtanSeries.lo = N3.frac (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_40dd7304386ddac8
  have hBridge5 : q11EdgeS001G012082P00AtanSeries.hi = N3.frac (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2faae406e4a03a7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082P00AtanSeries.lo) = N3.frac (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082P00AtanSeries.hi) = N3.frac (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082P00AtanShifted.lo = N3.frac (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_617ce62217acae7f
  have hBridge17 : q11EdgeS001G012082P00AtanShifted.hi = N3.frac (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5ff70716646b244
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082P00AtanSeries.lo) = q11EdgeS001G012082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082P00AtanSeries.hi) = q11EdgeS001G012082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e7c17a770483dc4b : q11EdgeS001G012082P00AtanPositive.lo = N3.frac (4506141074829077067420933720643783361247910996982431492638055107827431449227792038484529283721771752830392148713579568002041552009366030365618066440753117594913433683978030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_367940bab2909b68 : q11EdgeS001G012082P00AtanPositive.hi = N3.frac (4506141074831759165860415920708733129171183345750493587704080980344402694043205170633906038299230229701448933202055921998793779303614777372147558212899252975489252561406718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P00AtanPositive_exact : atanP q11EdgeS001G012082P00AtanMagnitude = q11EdgeS001G012082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082P00AtanMagnitude q11EdgeS001G012082P00AtanReduced q11EdgeS001G012082P00AtanShifted q11EdgeS001G012082P00AtanPositive
    q11EdgeS001G012082P00AtanReduced_exact q11EdgeS001G012082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P00AtanMagnitude = N3.frac (3592917335451693032157) (153768816950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (153768816950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153768816949999999999 rfl
  have hInt7 : (1 : Int) * 153768816950000000000 < (3592917335451693032157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3439148518501693032156 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082P00AtanShifted.lo = N3.frac (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_617ce62217acae7f
  have hBridge24 : q11EdgeS001G012082P00AtanShifted.hi = N3.frac (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e5ff70716646b244
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6613029138623224536034705666437091433537893344422333982415328772467824085389713973559526991761543919930872508500727608377568976310390683903075966253524384941791 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4506141074829077067420933720643783361247910996982431492638055107827431449227792038484529283721771752830392148713579568002041552009366030365618066440753117594913433683978030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P00AtanShifted.hi) = N3.frac (4506141074829077067420933720643783361247910996982431492638055107827431449227792038484529283721771752830392148713579568002041552009366030365618066440753117594913433683978030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6613029138482605334143843322173311327570631329067913406297425790187430065626815967023814983111257469923262313445286591025026582812255114972847947903647172852001 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4506141074831759165860415920708733129171183345750493587704080980344402694043205170633906038299230229701448933202055921998793779303614777372147558212899252975489252561406718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P00AtanShifted.lo) = N3.frac (4506141074831759165860415920708733129171183345750493587704080980344402694043205170633906038299230229701448933202055921998793779303614777372147558212899252975489252561406718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082P00AtanPositive.lo = N3.frac (4506141074829077067420933720643783361247910996982431492638055107827431449227792038484529283721771752830392148713579568002041552009366030365618066440753117594913433683978030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7c17a770483dc4b
  have hBridge46 : q11EdgeS001G012082P00AtanPositive.hi = N3.frac (4506141074831759165860415920708733129171183345750493587704080980344402694043205170633906038299230229701448933202055921998793779303614777372147558212899252975489252561406718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_367940bab2909b68
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4506141074829077067420933720643783361247910996982431492638055107827431449227792038484529283721771752830392148713579568002041552009366030365618066440753117594913433683978030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4506141074829077067420933720643783361247910996982431492638055107827431449227792038484529283721771752830392148713579568002041552009366030365618066440753117594913433683978030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P00AtanShifted.hi) = q11EdgeS001G012082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4506141074831759165860415920708733129171183345750493587704080980344402694043205170633906038299230229701448933202055921998793779303614777372147558212899252975489252561406718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4506141074831759165860415920708733129171183345750493587704080980344402694043205170633906038299230229701448933202055921998793779303614777372147558212899252975489252561406718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P00AtanShifted.lo) = q11EdgeS001G012082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082P00AtanValue_exact : atanI q11EdgeS001G012082P00AtanArgument = q11EdgeS001G012082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082P00AtanArgument q11EdgeS001G012082P00AtanMagnitude q11EdgeS001G012082P00AtanPositive q11EdgeS001G012082P00AtanValue
    q11EdgeS001G012082P00AtanMagnitude_exact q11EdgeS001G012082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P00AtanArgument = N3.frac (3592917335451693032157) (153768816950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (153768816950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153768816949999999999 rfl
  have hInt7 : (0 : Int) * 153768816950000000000 ≤ (3592917335451693032157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3592917335451693032157 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P00AtanPositive.lo = N3.frac (4506141074829077067420933720643783361247910996982431492638055107827431449227792038484529283721771752830392148713579568002041552009366030365618066440753117594913433683978030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7c17a770483dc4b
  have hBridge10 : q11EdgeS001G012082P00AtanPositive.hi = N3.frac (4506141074831759165860415920708733129171183345750493587704080980344402694043205170633906038299230229701448933202055921998793779303614777372147558212899252975489252561406718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_367940bab2909b68
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1680080889328 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4506141074829077067420933720643783361247910996982431492638055107827431449227792038484529283721771752830392148713579568002041552009366030365618066440753117594913433683978030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1478567232279649471540291089127817527527358299831564896405155822290220558680535922958490771380654245114898171995570261532995190379060366599105861332499052480112748749737951232 rfl
  have hInt13 : (4506141074829077067420933720643783361247910996982431492638055107827431449227792038484529283721771752830392148713579568002041552009366030365618066440753117594913433683978030557 : Int) * 1099511627776 < ((1680080889328 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1470430366373984739154591508744166548704614519448632172440341371227586378500435383535847254795752810062335641734948606439208636043127784002637809172769785919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G012082P00AtanPositive.lo) = N3.frac (1680080889328) 1099511627776 := root129_rdn_cert (1680080889328 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1680080889330 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4506141074831759165860415920708733129171183345750493587704080980344402694043205170633906038299230229701448933202055921998793779303614777372147558212899252975489252561406718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1478568054676558480836020744246444717838127907642333114025374201152307204987397625821581726749539564190727855319696243213767308154521014939758400071814080185878453218101428223 rfl
  have hInt17 : (4506141074831759165860415920708733129171183345750493587704080980344402694043205170633906038299230229701448933202055921998793779303614777372147558212899252975489252561406718499 : Int) * 1099511627776 ≤ (1680080889330 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1470429543977075729858861853625539358393844911637863954820122992365499732193573680672756299426867490986505958410822624758436518267667135661985270433454758214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G012082P00AtanPositive.hi) = N3.frac (1680080889330) 1099511627776 := root129_rup_cert (1680080889330 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082P00AtanValue.lo = N3.frac (105005055583) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G012082P00AtanValue.hi = N3.frac (840040444665) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680080889328 : Int) * 68719476736 = (105005055583 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082P00AtanPositive.lo) = q11EdgeS001G012082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680080889330 : Int) * 549755813888 = (840040444665 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082P00AtanPositive.hi) = q11EdgeS001G012082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082P00 : EV := ⟨⟨((-24725063459 : Rat) / 68719476736), ((-98900253835 : Rat) / 274877906944)⟩, ⟨((52737525069 : Rat) / 68719476736), ((843800401105 : Rat) / 1099511627776)⟩, ⟨((105005055583 : Rat) / 68719476736), ((840040444665 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G012082P00AtU_exact : edge q11EdgeS001G012082P00U q11EdgeS001G012082Y = q11EdgeS001G012082P00 := by
  refine q11Edge082_exact q11EdgeS001G012082P00U q11EdgeS001G012082Y q11EdgeS001G012082P00LogArgument q11EdgeS001G012082P00AtanArgument q11EdgeS001G012082P00LogValue q11EdgeS001G012082P00AtanValue q11EdgeS001G012082P00
    q11EdgeS001G012082P00LogArgument_exact q11EdgeS001G012082P00AtanArgument_exact q11EdgeS001G012082P00LogValue_exact q11EdgeS001G012082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P00U = N3.frac (10778752006355079096471) (5008115926149227645000) := rfl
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
  have hInt18 : (0 : Int) * 5008115926149227645000 ≤ (10778752006355079096471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10778752006355079096471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082P00LogValue.lo = N3.frac (52737525069) (34359738368) := rfl
  have hBridge25 : q11EdgeS001G012082P00LogValue.hi = N3.frac (843800401105) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (52737525069 : Int) * (68719476736 : Int) = (52737525069 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.lo) = N3.frac (52737525069) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (843800401105 : Int) * (1099511627776 : Int) = (843800401105 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.hi) = N3.frac (843800401105) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082P00AtanValue.lo = N3.frac (105005055583) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G012082P00AtanValue.hi = N3.frac (840040444665) (549755813888) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((52737525069 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-15981951667 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.lo) - (1 : Rat)) = N3.frac (-15981951667) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344155105878202943214945566720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10778752006355079096471 : Int) * (-15981951667 : Int) * (344155105878202943214945566720000 : Int) = (-172265493596146150959761552267157 : Int) * 5008115926149227645000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS001G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.lo) - (1 : Rat))) = N3.frac (-172265493596146150959761552267157) (344155105878202943214945566720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537742352934692098773352448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (105005055583 : Int) * (537742352934692098773352448 : Int) = (75686733612969855618046875 : Int) * 1001623185229845529 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082P00AtanValue.lo) = N3.frac (75686733612969855618046875) (537742352934692098773352448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344155105878202943214945566720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537742352934692098773352448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (26473469682938687939611197440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-172265493596146150959761552267157 : Int) * 537742352934692098773352448 + (75686733612969855618046875 : Int) * 344155105878202943214945566720000) * (26473469682938687939611197440000 : Int) = (-9525075698757341797247042482089 : Int) * 344155105878202943214945566720000 * 537742352934692098773352448 := rfl
  have hBridge57 : ((q11EdgeS001G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P00AtanValue.lo)) = N3.frac (-9525075698757341797247042482089) (26473469682938687939611197440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((843800401105 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-255711226671 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.hi) - (1 : Rat)) = N3.frac (-255711226671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10778752006355079096471 : Int) * (-255711226671 : Int) * (5506481694051247091439129067520000 : Int) = (-2756247897527559663349829757178041 : Int) * 5008115926149227645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2756247897527559663349829757178041) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (840040444665 : Int) * (4301938823477536790186819584 : Int) = (605493868904479636273828125 : Int) * 1001623185229845529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082P00AtanValue.hi) = N3.frac (605493868904479636273828125) (4301938823477536790186819584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2756247897527559663349829757178041 : Int) * 4301938823477536790186819584 + (605493868904479636273828125 : Int) * 5506481694051247091439129067520000) * (5506481694051247091439129067520000 : Int) = (-1981215745329825728919329757178041 : Int) * 5506481694051247091439129067520000 * 4301938823477536790186819584 := rfl
  have hBridge77 : ((q11EdgeS001G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P00AtanValue.hi)) = N3.frac (-1981215745329825728919329757178041) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (26473469682938687939611197440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-395601015344 : Int) * 26473469682938687939611197440000 ≤ (-9525075698757341797247042482089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18841202687460028772153804455936 rfl
  have hInt80 : (-9525075698757341797247042482089 : Int) * 1099511627776 < ((-395601015344 : Int)+1) * 26473469682938687939611197440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7632266995478659167457392984063 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P00AtanValue.lo))) = N3.frac (-395601015344) 1099511627776 := root129_rdn_cert (-395601015344 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5506481694051247091439129067520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-395601015340 : Int)-1) * 5506481694051247091439129067520000 < (-1981215745329825728919329757178041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265311854094549301915864671453183 rfl
  have hInt84 : (-1981215745329825728919329757178041 : Int) * 1099511627776 ≤ (-395601015340 : Int) * 5506481694051247091439129067520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5241169839956697789523264396066816 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P00AtanValue.hi))) = N3.frac (-395601015340) 1099511627776 := root129_rup_cert (-395601015340 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082P00.g.lo = N3.frac (-24725063459) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-395601015344 : Int) * 68719476736 = (-24725063459 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P00AtanValue.lo))) = q11EdgeS001G012082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082P00.g.hi = N3.frac (-98900253835) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-395601015340 : Int) * 274877906944 = (-98900253835 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P00AtanValue.hi))) = q11EdgeS001G012082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082P00.l.lo = N3.frac (52737525069) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (52737525069 : Int) * 68719476736 = (52737525069 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.lo) = q11EdgeS001G012082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082P00.l.hi = N3.frac (843800401105) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (843800401105 : Int) * 1099511627776 = (843800401105 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P00LogValue.hi) = q11EdgeS001G012082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082P00.a.lo = N3.frac (105005055583) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (105005055583 : Int) * 68719476736 = (105005055583 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G012082P00AtanValue.lo = q11EdgeS001G012082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082P00.a.hi = N3.frac (840040444665) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (840040444665 : Int) * 549755813888 = (840040444665 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G012082P00AtanValue.hi = q11EdgeS001G012082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082P00_exact : edge (q11EdgeS001G012082X - pinnedEdge 0) q11EdgeS001G012082Y = q11EdgeS001G012082P00 := by
  rw [q11EdgeS001G012082P00U_exact]
  exact q11EdgeS001G012082P00AtU_exact

end Li2Lean.P0.Q11Data
end
