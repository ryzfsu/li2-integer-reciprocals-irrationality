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
def q11EdgeS001G012082F00U : Rat := ((14534838950966999830221 : Rat) / 5008115926149227645000)
def q11EdgeS001G012082F00LogArgument : Rat := ((211474346972143299560536744487547442824908841 : Rat) / 25081225129749536167070217430032246025000000)
def q11EdgeS001G012082F00AtanArgument : Rat := ((692135188141285706201 : Rat) / 21966973850000000000)
theorem q11EdgeS001G012082F00U_exact : q11EdgeS001G012082X + frequencyEdge 0 = q11EdgeS001G012082F00U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 2 + (1 : Int) * 5008115926149227645000) * (5008115926149227645000 : Int) = (14534838950966999830221 : Int) * 5008115926149227645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G012082X + frequencyEdge 0) = N3.frac (14534838950966999830221) (5008115926149227645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082F00U = N3.frac (14534838950966999830221) (5008115926149227645000) := rfl
  have hInt9 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14534838950966999830221 : Int) * 5008115926149227645000 = (14534838950966999830221 : Int) * 5008115926149227645000 := rfl
  have hBridge12 : (q11EdgeS001G012082X + frequencyEdge 0) = q11EdgeS001G012082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082F00LogArgument_exact : q11EdgeS001G012082F00U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082F00LogArgument := by
  have hBridge1 : q11EdgeS001G012082F00U = N3.frac (14534838950966999830221) (5008115926149227645000) := rfl
  have hInt2 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14534838950966999830221 : Int) * (14534838950966999830221 : Int) * (25081225129749536167070217430032246025000000 : Int) = (211261543330547476094814244487547442824908841 : Int) * 5008115926149227645000 * 5008115926149227645000 := rfl
  have hBridge6 : (q11EdgeS001G012082F00U * q11EdgeS001G012082F00U) = N3.frac (211261543330547476094814244487547442824908841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00U ^ 2) = (q11EdgeS001G012082F00U * q11EdgeS001G012082F00U) := pow_two q11EdgeS001G012082F00U
  have hBridge8 : (q11EdgeS001G012082F00U ^ 2) = N3.frac (211261543330547476094814244487547442824908841) (25081225129749536167070217430032246025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211261543330547476094814244487547442824908841 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 25081225129749536167070217430032246025000000) * (25081225129749536167070217430032246025000000 : Int) = (211474346972143299560536744487547442824908841 : Int) * 25081225129749536167070217430032246025000000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082F00U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (211474346972143299560536744487547442824908841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082F00LogArgument = N3.frac (211474346972143299560536744487547442824908841) (25081225129749536167070217430032246025000000) := rfl
  have hInt23 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211474346972143299560536744487547442824908841 : Int) * 25081225129749536167070217430032246025000000 = (211474346972143299560536744487547442824908841 : Int) * 25081225129749536167070217430032246025000000 := rfl
  have hBridge26 : ((q11EdgeS001G012082F00U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082F00AtanArgument_exact : q11EdgeS001G012082F00U / q11EdgeS001G012082Y = q11EdgeS001G012082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G012082F00U = N3.frac (14534838950966999830221) (5008115926149227645000) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21966973850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14534838950966999830221 : Int) * 1001623185229845529 * (21966973850000000000 : Int) = (692135188141285706201 : Int) * 5008115926149227645000 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082F00U / q11EdgeS001G012082Y) = N3.frac (692135188141285706201) (21966973850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082F00AtanArgument = N3.frac (692135188141285706201) (21966973850000000000) := rfl
  have hInt10 : (21966973850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21966973850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (692135188141285706201 : Int) * 21966973850000000000 = (692135188141285706201 : Int) * 21966973850000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082F00U / q11EdgeS001G012082Y) = q11EdgeS001G012082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082F00LogK : Int := 3
def q11EdgeS001G012082F00LogDown : Rat := ((1158827480861 : Rat) / 1099511627776)
def q11EdgeS001G012082F00LogUp : Rat := ((579413740431 : Rat) / 549755813888)
def q11EdgeS001G012082F00LogY : Rat := ((59315853085 : Rat) / 2258339108637)
theorem q11EdgeS001G012082F00LogK_exact : logRed q11EdgeS001G012082F00LogArgument = q11EdgeS001G012082F00LogK := by
  have hBridge1 : q11EdgeS001G012082F00LogArgument = N3.frac (211474346972143299560536744487547442824908841) (25081225129749536167070217430032246025000000) := rfl
  have hInt2 : (25081225129749536167070217430032246025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2558283350294973314347160872756892216092761 : Int) * 211474346972143299560536744487547442824908841 + (-21570369791530953161268390625694070210001481 : Int) * 25081225129749536167070217430032246025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082F00LogArgument.num = (211474346972143299560536744487547442824908841 : Int) ∧ q11EdgeS001G012082F00LogArgument.den = (25081225129749536167070217430032246025000000 : Nat) := N3.canonical hInt2 (2558283350294973314347160872756892216092761) (-21570369791530953161268390625694070210001481) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211474346972143299560536744487547442824908841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211474346972143299560536744487547442824908841 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211474346972143299560536744487547442824908841 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25081225129749536167070217430032246025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25081225129749536167070217430032246025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25081225129749536167070217430032246025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200649801037996289336561739440257968200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211474346972143299560536744487547442824908841 : Int) * 1 * (200649801037996289336561739440257968200000000 : Int) = (211474346972143299560536744487547442824908841 : Int) * 25081225129749536167070217430032246025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082F00LogArgument / pow2z (3 : Int)) = N3.frac (211474346972143299560536744487547442824908841) (200649801037996289336561739440257968200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200649801037996289336561739440257968200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200649801037996289336561739440257968199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211474346972143299560536744487547442824908841 : Int) * 3 ≤ (4 : Int) * 200649801037996289336561739440257968200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168176163235555258664636724298389544325273477 rfl
  have hBridge42 : (q11EdgeS001G012082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200649801037996289336561739440257968200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200649801037996289336561739440257968199999999 rfl
  have hInt45 : (2 : Int) * 200649801037996289336561739440257968200000000 ≤ (211474346972143299560536744487547442824908841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233123438840437320008486754582126392074726523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G012082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G012082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211474346972143299560536744487547442824908841 : Int) - (Nat.log2 25081225129749536167070217430032246025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G012082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G012082F00LogDown_exact : rdn (q11EdgeS001G012082F00LogArgument / pow2z q11EdgeS001G012082F00LogK) = q11EdgeS001G012082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G012082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G012082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F00LogArgument = N3.frac (211474346972143299560536744487547442824908841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200649801037996289336561739440257968200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211474346972143299560536744487547442824908841 : Int) * 1 * (200649801037996289336561739440257968200000000 : Int) = (211474346972143299560536744487547442824908841 : Int) * 25081225129749536167070217430032246025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F00LogArgument / pow2z q11EdgeS001G012082F00LogK) = N3.frac (211474346972143299560536744487547442824908841) (200649801037996289336561739440257968200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200649801037996289336561739440257968200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1158827480861 : Int) * 200649801037996289336561739440257968200000000 ≤ (211474346972143299560536744487547442824908841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85793312383823885012674325253564906523567616 rfl
  have hInt18 : (211474346972143299560536744487547442824908841 : Int) * 1099511627776 < ((1158827480861 : Int)+1) * 200649801037996289336561739440257968200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114856488654172404323887414186693061676432383 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082F00LogArgument / pow2z q11EdgeS001G012082F00LogK)) = N3.frac (1158827480861) 1099511627776 := root129_rdn_cert (1158827480861 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082F00LogDown = N3.frac (1158827480861) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158827480861 : Int) * 1099511627776 = (1158827480861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082F00LogArgument / pow2z q11EdgeS001G012082F00LogK)) = q11EdgeS001G012082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082F00LogUp_exact : rup (q11EdgeS001G012082F00LogArgument / pow2z q11EdgeS001G012082F00LogK) = q11EdgeS001G012082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G012082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G012082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F00LogArgument = N3.frac (211474346972143299560536744487547442824908841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200649801037996289336561739440257968200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211474346972143299560536744487547442824908841 : Int) * 1 * (200649801037996289336561739440257968200000000 : Int) = (211474346972143299560536744487547442824908841 : Int) * 25081225129749536167070217430032246025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F00LogArgument / pow2z q11EdgeS001G012082F00LogK) = N3.frac (211474346972143299560536744487547442824908841) (200649801037996289336561739440257968200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200649801037996289336561739440257968200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1158827480862 : Int)-1) * 200649801037996289336561739440257968200000000 < (211474346972143299560536744487547442824908841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85793312383823885012674325253564906523567615 rfl
  have hInt18 : (211474346972143299560536744487547442824908841 : Int) * 1099511627776 ≤ (1158827480862 : Int) * 200649801037996289336561739440257968200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114856488654172404323887414186693061676432384 rfl
  have hBridge19 : (rup (q11EdgeS001G012082F00LogArgument / pow2z q11EdgeS001G012082F00LogK)) = N3.frac (1158827480862) 1099511627776 := root129_rup_cert (1158827480862 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082F00LogUp = N3.frac (579413740431) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1158827480862 : Int) * 549755813888 = (579413740431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082F00LogArgument / pow2z q11EdgeS001G012082F00LogK)) = q11EdgeS001G012082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082F00LogY_exact : logCoordinate q11EdgeS001G012082F00LogDown = q11EdgeS001G012082F00LogY := by
  have hBridge1 : q11EdgeS001G012082F00LogDown = N3.frac (1158827480861) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1158827480861 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (59315853085 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082F00LogDown - (1 : Rat)) = N3.frac (59315853085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1158827480861 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2258339108637 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082F00LogDown + (1 : Rat)) = N3.frac (2258339108637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59315853085 : Int) * 1099511627776 * (2258339108637 : Int) = (59315853085 : Int) * 1099511627776 * (2258339108637 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082F00LogDown - (1 : Rat)) / (q11EdgeS001G012082F00LogDown + (1 : Rat))) = N3.frac (59315853085) (2258339108637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082F00LogDown = ((q11EdgeS001G012082F00LogDown - (1 : Rat)) / (q11EdgeS001G012082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082F00LogDown = N3.frac (59315853085) (2258339108637) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt23 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59315853085 : Int) * 2258339108637 = (59315853085 : Int) * 2258339108637 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082F00LogDown = q11EdgeS001G012082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082F00LogH0 : Rat := ((88585149594613427760241093826846865832411648861692696585182892947867377132394856177916246498497359144930916791181235093733716 : Rat) / 88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791)
def q11EdgeS001G012082F00LogH1 : Rat := ((5790836100881043085964131398771796404145663474798214157309995903790517366369502419444671529158223333 : Rat) / 17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239)
def q11EdgeS001G012082F00LogH2 : Rat := ((3406579025938887367879490581765964360883728617110577754466717499296212500256 : Rat) / 17024501636997373090615235977419416217977834360277102894359334394238270143155)
def q11EdgeS001G012082F00LogH3 : Rat := ((95424775426393885117927267368658324573187823476557 : Rat) / 667615009883343911399260129709223881694185157085599)
def q11EdgeS001G012082F00LogH4 : Rat := ((2078989487386584011264092 : Rat) / 18700350275197652189325153)
def q11EdgeS001G012082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082F00LogP1 : Rat := ((3518370427201304017225 : Rat) / 5100095529599359687997769)
def q11EdgeS001G012082F00LogP2 : Rat := ((12378930463004686531122000517500923096700625 : Rat) / 26010974411039373171399745313346385001072148977361)
def q11EdgeS001G012082F00LogP3 : Rat := ((43553662861417035084656634392570652459384205009428497955668265625 : Rat) / 132658454314265244861936903720151295205022085924237165410592216058999507609)
def q11EdgeS001G012082F00LogP4 : Rat := ((153237919407905422854743881514761840584164775570791849996364108437254393704760875390625 : Rat) / 676570789811745066028518935041366067806801217143134075959252385189505358366181883399656238090524321)
def q11EdgeS001G012082F00LogP5 : Rat := ((539147763970631198553072944424252294856824727512093500043568478428414740558870459383057187871015453603515625 : Rat) / 3450575660576389020429830879174635017239953531093850187934981593481241574101879628720711276953597977185186548723791888239849)
def q11EdgeS001G012082F00LogP6 : Rat := ((1896921548645977516277861214823754006892197472072487079268114947380502906905227918680159839737354469438946914182865172695556640625 : Rat) / 17598265501049999157394630314257398399362620912854882381690455378642557249831295324705954377822705840546928089401412716116310117657284986104448896881)
theorem q11EdgeS001G012082F00LogH6_exact : hsum (q11EdgeS001G012082F00LogY ^ 2) 6 0 = q11EdgeS001G012082F00LogH6 := by
  have hBridge1 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt2 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge6 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge8 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082F00LogH5_exact : hsum (q11EdgeS001G012082F00LogY ^ 2) 5 1 = q11EdgeS001G012082F00LogH5 := by
  have hBridge1 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt2 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge6 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge8 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3518370427201304017225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5100095529599359687997769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH6)) = q11EdgeS001G012082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F00LogY ^ 2) 5 0 q11EdgeS001G012082F00LogH6 q11EdgeS001G012082F00LogH5 q11EdgeS001G012082F00LogH6_exact hBridge32
theorem q11EdgeS001G012082F00LogH4_exact : hsum (q11EdgeS001G012082F00LogY ^ 2) 4 2 = q11EdgeS001G012082F00LogH4 := by
  have hBridge1 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt2 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge6 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge8 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F00LogH4 = N3.frac (2078989487386584011264092) (18700350275197652189325153) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56101050825592956567975459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3518370427201304017225 : Int) * (1 : Int) * (56101050825592956567975459 : Int) = (3518370427201304017225 : Int) * 5100095529599359687997769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH5) = N3.frac (3518370427201304017225) (56101050825592956567975459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56101050825592956567975459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18700350275197652189325153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56101050825592956567975459 + (3518370427201304017225 : Int) * 9) * (18700350275197652189325153 : Int) = (2078989487386584011264092 : Int) * 9 * 56101050825592956567975459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH5)) = N3.frac (2078989487386584011264092) (18700350275197652189325153) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18700350275197652189325153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18700350275197652189325153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2078989487386584011264092 : Int) * 18700350275197652189325153 = (2078989487386584011264092 : Int) * 18700350275197652189325153 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH5)) = q11EdgeS001G012082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F00LogY ^ 2) 4 1 q11EdgeS001G012082F00LogH5 q11EdgeS001G012082F00LogH4 q11EdgeS001G012082F00LogH5_exact hBridge32
theorem q11EdgeS001G012082F00LogH3_exact : hsum (q11EdgeS001G012082F00LogY ^ 2) 3 3 = q11EdgeS001G012082F00LogH3 := by
  have hBridge1 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt2 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge6 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge8 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F00LogH3 = N3.frac (95424775426393885117927267368658324573187823476557) (667615009883343911399260129709223881694185157085599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F00LogH4 = N3.frac (2078989487386584011264092) (18700350275197652189325153) := rfl
  have hInt19 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18700350275197652189325153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95373572840477701628465732815603411670597879583657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3518370427201304017225 : Int) * (2078989487386584011264092 : Int) * (95373572840477701628465732815603411670597879583657 : Int) = (7314655130883355637362079007844700369991984700 : Int) * 5100095529599359687997769 * 18700350275197652189325153 := rfl
  have hBridge23 : ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH4) = N3.frac (7314655130883355637362079007844700369991984700) (95373572840477701628465732815603411670597879583657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95373572840477701628465732815603411670597879583657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (667615009883343911399260129709223881694185157085599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 95373572840477701628465732815603411670597879583657 + (7314655130883355637362079007844700369991984700 : Int) * 7) * (667615009883343911399260129709223881694185157085599 : Int) = (95424775426393885117927267368658324573187823476557 : Int) * 7 * 95373572840477701628465732815603411670597879583657 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH4)) = N3.frac (95424775426393885117927267368658324573187823476557) (667615009883343911399260129709223881694185157085599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (667615009883343911399260129709223881694185157085599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (667615009883343911399260129709223881694185157085599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95424775426393885117927267368658324573187823476557 : Int) * 667615009883343911399260129709223881694185157085599 = (95424775426393885117927267368658324573187823476557 : Int) * 667615009883343911399260129709223881694185157085599 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH4)) = q11EdgeS001G012082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F00LogY ^ 2) 3 2 q11EdgeS001G012082F00LogH4 q11EdgeS001G012082F00LogH3 q11EdgeS001G012082F00LogH4_exact hBridge32
theorem q11EdgeS001G012082F00LogH2_exact : hsum (q11EdgeS001G012082F00LogY ^ 2) 2 4 = q11EdgeS001G012082F00LogH2 := by
  have hBridge1 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt2 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge6 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge8 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F00LogH2 = N3.frac (3406579025938887367879490581765964360883728617110577754466717499296212500256) (17024501636997373090615235977419416217977834360277102894359334394238270143155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F00LogH3 = N3.frac (95424775426393885117927267368658324573187823476557) (667615009883343911399260129709223881694185157085599) := rfl
  have hInt19 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (667615009883343911399260129709223881694185157085599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3404900327399474618123047195483883243595566872055420578871866878847654028631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3518370427201304017225 : Int) * (95424775426393885117927267368658324573187823476557 : Int) * (3404900327399474618123047195483883243595566872055420578871866878847654028631 : Int) = (335739707882549951288677256416223457632349011031435118970124089711694325 : Int) * 5100095529599359687997769 * 667615009883343911399260129709223881694185157085599 := rfl
  have hBridge23 : ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH3) = N3.frac (335739707882549951288677256416223457632349011031435118970124089711694325) (3404900327399474618123047195483883243595566872055420578871866878847654028631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3404900327399474618123047195483883243595566872055420578871866878847654028631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17024501636997373090615235977419416217977834360277102894359334394238270143155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3404900327399474618123047195483883243595566872055420578871866878847654028631 + (335739707882549951288677256416223457632349011031435118970124089711694325 : Int) * 5) * (17024501636997373090615235977419416217977834360277102894359334394238270143155 : Int) = (3406579025938887367879490581765964360883728617110577754466717499296212500256 : Int) * 5 * 3404900327399474618123047195483883243595566872055420578871866878847654028631 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH3)) = N3.frac (3406579025938887367879490581765964360883728617110577754466717499296212500256) (17024501636997373090615235977419416217977834360277102894359334394238270143155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17024501636997373090615235977419416217977834360277102894359334394238270143155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17024501636997373090615235977419416217977834360277102894359334394238270143155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3406579025938887367879490581765964360883728617110577754466717499296212500256 : Int) * 17024501636997373090615235977419416217977834360277102894359334394238270143155 = (3406579025938887367879490581765964360883728617110577754466717499296212500256 : Int) * 17024501636997373090615235977419416217977834360277102894359334394238270143155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH3)) = q11EdgeS001G012082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F00LogY ^ 2) 2 3 q11EdgeS001G012082F00LogH3 q11EdgeS001G012082F00LogH2 q11EdgeS001G012082F00LogH3_exact hBridge32
theorem q11EdgeS001G012082F00LogH1_exact : hsum (q11EdgeS001G012082F00LogY ^ 2) 1 5 = q11EdgeS001G012082F00LogH1 := by
  have hBridge1 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt2 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge6 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge8 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F00LogH1 = N3.frac (5790836100881043085964131398771796404145663474798214157309995903790517366369502419444671529158223333) (17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F00LogH2 = N3.frac (3406579025938887367879490581765964360883728617110577754466717499296212500256) (17024501636997373090615235977419416217977834360277102894359334394238270143155) := rfl
  have hInt19 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17024501636997373090615235977419416217977834360277102894359334394238270143155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3518370427201304017225 : Int) * (3406579025938887367879490581765964360883728617110577754466717499296212500256 : Int) * (17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239 : Int) = (2397121380557521053469398973442268465253061462511507436392163835860411458835194803168158828181920 : Int) * 5100095529599359687997769 * 17024501636997373090615235977419416217977834360277102894359334394238270143155 := rfl
  have hBridge23 : ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH2) = N3.frac (2397121380557521053469398973442268465253061462511507436392163835860411458835194803168158828181920) (17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239 + (2397121380557521053469398973442268465253061462511507436392163835860411458835194803168158828181920 : Int) * 3) * (17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239 : Int) = (5790836100881043085964131398771796404145663474798214157309995903790517366369502419444671529158223333 : Int) * 3 * 17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH2)) = N3.frac (5790836100881043085964131398771796404145663474798214157309995903790517366369502419444671529158223333) (17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5790836100881043085964131398771796404145663474798214157309995903790517366369502419444671529158223333 : Int) * 17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239 = (5790836100881043085964131398771796404145663474798214157309995903790517366369502419444671529158223333 : Int) * 17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH2)) = q11EdgeS001G012082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F00LogY ^ 2) 1 4 q11EdgeS001G012082F00LogH2 q11EdgeS001G012082F00LogH1 q11EdgeS001G012082F00LogH2_exact hBridge32
theorem q11EdgeS001G012082F00LogH0_exact : hsum (q11EdgeS001G012082F00LogY ^ 2) 0 6 = q11EdgeS001G012082F00LogH0 := by
  have hBridge1 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt2 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge6 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge8 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F00LogH0 = N3.frac (88585149594613427760241093826846865832411648861692696585182892947867377132394856177916246498497359144930916791181235093733716) (88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F00LogH1 = N3.frac (5790836100881043085964131398771796404145663474798214157309995903790517366369502419444671529158223333) (17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239) := rfl
  have hInt19 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3518370427201304017225 : Int) * (5790836100881043085964131398771796404145663474798214157309995903790517366369502419444671529158223333 : Int) * (88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791 : Int) = (20374306486109569208767928031233723252841563617208428185032048515510063779945707417990390021677730511128707270576628910925 : Int) * 5100095529599359687997769 * 17365316938501456694731985999395062407041231240007107949620811219863970864732001673924510110990124239 := rfl
  have hBridge23 : ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH1) = N3.frac (20374306486109569208767928031233723252841563617208428185032048515510063779945707417990390021677730511128707270576628910925) (88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791 + (20374306486109569208767928031233723252841563617208428185032048515510063779945707417990390021677730511128707270576628910925 : Int) * 1) * (88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791 : Int) = (88585149594613427760241093826846865832411648861692696585182892947867377132394856177916246498497359144930916791181235093733716 : Int) * 1 * 88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH1)) = N3.frac (88585149594613427760241093826846865832411648861692696585182892947867377132394856177916246498497359144930916791181235093733716) (88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (88585149594613427760241093826846865832411648861692696585182892947867377132394856177916246498497359144930916791181235093733716 : Int) * 88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791 = (88585149594613427760241093826846865832411648861692696585182892947867377132394856177916246498497359144930916791181235093733716 : Int) * 88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082F00LogY ^ 2) * q11EdgeS001G012082F00LogH1)) = q11EdgeS001G012082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F00LogY ^ 2) 0 5 q11EdgeS001G012082F00LogH1 q11EdgeS001G012082F00LogH0 q11EdgeS001G012082F00LogH1_exact hBridge32
theorem q11EdgeS001G012082F00LogP0_exact : (q11EdgeS001G012082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082F00LogP0 := by
  have hBridge1 : q11EdgeS001G012082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082F00LogP1_exact : (q11EdgeS001G012082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082F00LogP1 := by
  have hBridge1 : q11EdgeS001G012082F00LogP1 = N3.frac (3518370427201304017225) (5100095529599359687997769) := rfl
  have hBridge2 : q11EdgeS001G012082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt4 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge8 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge10 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3518370427201304017225 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 1 * 5100095529599359687997769 := rfl
  have hBridge15 : (q11EdgeS001G012082F00LogP0 * (q11EdgeS001G012082F00LogY ^ 2)) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3518370427201304017225 : Int) * 5100095529599359687997769 = (3518370427201304017225 : Int) * 5100095529599359687997769 := rfl
  have hBridge19 : (q11EdgeS001G012082F00LogP0 * (q11EdgeS001G012082F00LogY ^ 2)) = q11EdgeS001G012082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F00LogY ^ 2) 0 q11EdgeS001G012082F00LogP0 q11EdgeS001G012082F00LogP1 q11EdgeS001G012082F00LogP0_exact hBridge19
theorem q11EdgeS001G012082F00LogP2_exact : (q11EdgeS001G012082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082F00LogP2 := by
  have hBridge1 : q11EdgeS001G012082F00LogP2 = N3.frac (12378930463004686531122000517500923096700625) (26010974411039373171399745313346385001072148977361) := rfl
  have hBridge2 : q11EdgeS001G012082F00LogP1 = N3.frac (3518370427201304017225) (5100095529599359687997769) := rfl
  have hBridge3 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt4 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge8 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge10 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge9.trans hBridge8
  have hInt11 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26010974411039373171399745313346385001072148977361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3518370427201304017225 : Int) * (3518370427201304017225 : Int) * (26010974411039373171399745313346385001072148977361 : Int) = (12378930463004686531122000517500923096700625 : Int) * 5100095529599359687997769 * 5100095529599359687997769 := rfl
  have hBridge15 : (q11EdgeS001G012082F00LogP1 * (q11EdgeS001G012082F00LogY ^ 2)) = N3.frac (12378930463004686531122000517500923096700625) (26010974411039373171399745313346385001072148977361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26010974411039373171399745313346385001072148977361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26010974411039373171399745313346385001072148977361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12378930463004686531122000517500923096700625 : Int) * 26010974411039373171399745313346385001072148977361 = (12378930463004686531122000517500923096700625 : Int) * 26010974411039373171399745313346385001072148977361 := rfl
  have hBridge19 : (q11EdgeS001G012082F00LogP1 * (q11EdgeS001G012082F00LogY ^ 2)) = q11EdgeS001G012082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F00LogY ^ 2) 1 q11EdgeS001G012082F00LogP1 q11EdgeS001G012082F00LogP2 q11EdgeS001G012082F00LogP1_exact hBridge19
theorem q11EdgeS001G012082F00LogP3_exact : (q11EdgeS001G012082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082F00LogP3 := by
  have hBridge1 : q11EdgeS001G012082F00LogP3 = N3.frac (43553662861417035084656634392570652459384205009428497955668265625) (132658454314265244861936903720151295205022085924237165410592216058999507609) := rfl
  have hBridge2 : q11EdgeS001G012082F00LogP2 = N3.frac (12378930463004686531122000517500923096700625) (26010974411039373171399745313346385001072148977361) := rfl
  have hBridge3 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt4 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge8 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge10 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge9.trans hBridge8
  have hInt11 : (26010974411039373171399745313346385001072148977361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132658454314265244861936903720151295205022085924237165410592216058999507609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12378930463004686531122000517500923096700625 : Int) * (3518370427201304017225 : Int) * (132658454314265244861936903720151295205022085924237165410592216058999507609 : Int) = (43553662861417035084656634392570652459384205009428497955668265625 : Int) * 26010974411039373171399745313346385001072148977361 * 5100095529599359687997769 := rfl
  have hBridge15 : (q11EdgeS001G012082F00LogP2 * (q11EdgeS001G012082F00LogY ^ 2)) = N3.frac (43553662861417035084656634392570652459384205009428497955668265625) (132658454314265244861936903720151295205022085924237165410592216058999507609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132658454314265244861936903720151295205022085924237165410592216058999507609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132658454314265244861936903720151295205022085924237165410592216058999507609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43553662861417035084656634392570652459384205009428497955668265625 : Int) * 132658454314265244861936903720151295205022085924237165410592216058999507609 = (43553662861417035084656634392570652459384205009428497955668265625 : Int) * 132658454314265244861936903720151295205022085924237165410592216058999507609 := rfl
  have hBridge19 : (q11EdgeS001G012082F00LogP2 * (q11EdgeS001G012082F00LogY ^ 2)) = q11EdgeS001G012082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F00LogY ^ 2) 2 q11EdgeS001G012082F00LogP2 q11EdgeS001G012082F00LogP3 q11EdgeS001G012082F00LogP2_exact hBridge19
theorem q11EdgeS001G012082F00LogP4_exact : (q11EdgeS001G012082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082F00LogP4 := by
  have hBridge1 : q11EdgeS001G012082F00LogP4 = N3.frac (153237919407905422854743881514761840584164775570791849996364108437254393704760875390625) (676570789811745066028518935041366067806801217143134075959252385189505358366181883399656238090524321) := rfl
  have hBridge2 : q11EdgeS001G012082F00LogP3 = N3.frac (43553662861417035084656634392570652459384205009428497955668265625) (132658454314265244861936903720151295205022085924237165410592216058999507609) := rfl
  have hBridge3 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt4 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge8 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge10 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge9.trans hBridge8
  have hInt11 : (132658454314265244861936903720151295205022085924237165410592216058999507609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (676570789811745066028518935041366067806801217143134075959252385189505358366181883399656238090524321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43553662861417035084656634392570652459384205009428497955668265625 : Int) * (3518370427201304017225 : Int) * (676570789811745066028518935041366067806801217143134075959252385189505358366181883399656238090524321 : Int) = (153237919407905422854743881514761840584164775570791849996364108437254393704760875390625 : Int) * 132658454314265244861936903720151295205022085924237165410592216058999507609 * 5100095529599359687997769 := rfl
  have hBridge15 : (q11EdgeS001G012082F00LogP3 * (q11EdgeS001G012082F00LogY ^ 2)) = N3.frac (153237919407905422854743881514761840584164775570791849996364108437254393704760875390625) (676570789811745066028518935041366067806801217143134075959252385189505358366181883399656238090524321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (676570789811745066028518935041366067806801217143134075959252385189505358366181883399656238090524321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (676570789811745066028518935041366067806801217143134075959252385189505358366181883399656238090524321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153237919407905422854743881514761840584164775570791849996364108437254393704760875390625 : Int) * 676570789811745066028518935041366067806801217143134075959252385189505358366181883399656238090524321 = (153237919407905422854743881514761840584164775570791849996364108437254393704760875390625 : Int) * 676570789811745066028518935041366067806801217143134075959252385189505358366181883399656238090524321 := rfl
  have hBridge19 : (q11EdgeS001G012082F00LogP3 * (q11EdgeS001G012082F00LogY ^ 2)) = q11EdgeS001G012082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F00LogY ^ 2) 3 q11EdgeS001G012082F00LogP3 q11EdgeS001G012082F00LogP4 q11EdgeS001G012082F00LogP3_exact hBridge19
theorem q11EdgeS001G012082F00LogP5_exact : (q11EdgeS001G012082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082F00LogP5 := by
  have hBridge1 : q11EdgeS001G012082F00LogP5 = N3.frac (539147763970631198553072944424252294856824727512093500043568478428414740558870459383057187871015453603515625) (3450575660576389020429830879174635017239953531093850187934981593481241574101879628720711276953597977185186548723791888239849) := rfl
  have hBridge2 : q11EdgeS001G012082F00LogP4 = N3.frac (153237919407905422854743881514761840584164775570791849996364108437254393704760875390625) (676570789811745066028518935041366067806801217143134075959252385189505358366181883399656238090524321) := rfl
  have hBridge3 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt4 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge8 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge10 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge9.trans hBridge8
  have hInt11 : (676570789811745066028518935041366067806801217143134075959252385189505358366181883399656238090524321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3450575660576389020429830879174635017239953531093850187934981593481241574101879628720711276953597977185186548723791888239849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153237919407905422854743881514761840584164775570791849996364108437254393704760875390625 : Int) * (3518370427201304017225 : Int) * (3450575660576389020429830879174635017239953531093850187934981593481241574101879628720711276953597977185186548723791888239849 : Int) = (539147763970631198553072944424252294856824727512093500043568478428414740558870459383057187871015453603515625 : Int) * 676570789811745066028518935041366067806801217143134075959252385189505358366181883399656238090524321 * 5100095529599359687997769 := rfl
  have hBridge15 : (q11EdgeS001G012082F00LogP4 * (q11EdgeS001G012082F00LogY ^ 2)) = N3.frac (539147763970631198553072944424252294856824727512093500043568478428414740558870459383057187871015453603515625) (3450575660576389020429830879174635017239953531093850187934981593481241574101879628720711276953597977185186548723791888239849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3450575660576389020429830879174635017239953531093850187934981593481241574101879628720711276953597977185186548723791888239849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3450575660576389020429830879174635017239953531093850187934981593481241574101879628720711276953597977185186548723791888239849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (539147763970631198553072944424252294856824727512093500043568478428414740558870459383057187871015453603515625 : Int) * 3450575660576389020429830879174635017239953531093850187934981593481241574101879628720711276953597977185186548723791888239849 = (539147763970631198553072944424252294856824727512093500043568478428414740558870459383057187871015453603515625 : Int) * 3450575660576389020429830879174635017239953531093850187934981593481241574101879628720711276953597977185186548723791888239849 := rfl
  have hBridge19 : (q11EdgeS001G012082F00LogP4 * (q11EdgeS001G012082F00LogY ^ 2)) = q11EdgeS001G012082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F00LogY ^ 2) 4 q11EdgeS001G012082F00LogP4 q11EdgeS001G012082F00LogP5 q11EdgeS001G012082F00LogP4_exact hBridge19
theorem q11EdgeS001G012082F00LogP6_exact : (q11EdgeS001G012082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082F00LogP6 := by
  have hBridge1 : q11EdgeS001G012082F00LogP6 = N3.frac (1896921548645977516277861214823754006892197472072487079268114947380502906905227918680159839737354469438946914182865172695556640625) (17598265501049999157394630314257398399362620912854882381690455378642557249831295324705954377822705840546928089401412716116310117657284986104448896881) := rfl
  have hBridge2 : q11EdgeS001G012082F00LogP5 = N3.frac (539147763970631198553072944424252294856824727512093500043568478428414740558870459383057187871015453603515625) (3450575660576389020429830879174635017239953531093850187934981593481241574101879628720711276953597977185186548723791888239849) := rfl
  have hBridge3 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hInt4 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge8 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge10 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge9.trans hBridge8
  have hInt11 : (3450575660576389020429830879174635017239953531093850187934981593481241574101879628720711276953597977185186548723791888239849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17598265501049999157394630314257398399362620912854882381690455378642557249831295324705954377822705840546928089401412716116310117657284986104448896881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (539147763970631198553072944424252294856824727512093500043568478428414740558870459383057187871015453603515625 : Int) * (3518370427201304017225 : Int) * (17598265501049999157394630314257398399362620912854882381690455378642557249831295324705954377822705840546928089401412716116310117657284986104448896881 : Int) = (1896921548645977516277861214823754006892197472072487079268114947380502906905227918680159839737354469438946914182865172695556640625 : Int) * 3450575660576389020429830879174635017239953531093850187934981593481241574101879628720711276953597977185186548723791888239849 * 5100095529599359687997769 := rfl
  have hBridge15 : (q11EdgeS001G012082F00LogP5 * (q11EdgeS001G012082F00LogY ^ 2)) = N3.frac (1896921548645977516277861214823754006892197472072487079268114947380502906905227918680159839737354469438946914182865172695556640625) (17598265501049999157394630314257398399362620912854882381690455378642557249831295324705954377822705840546928089401412716116310117657284986104448896881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17598265501049999157394630314257398399362620912854882381690455378642557249831295324705954377822705840546928089401412716116310117657284986104448896881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17598265501049999157394630314257398399362620912854882381690455378642557249831295324705954377822705840546928089401412716116310117657284986104448896881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1896921548645977516277861214823754006892197472072487079268114947380502906905227918680159839737354469438946914182865172695556640625 : Int) * 17598265501049999157394630314257398399362620912854882381690455378642557249831295324705954377822705840546928089401412716116310117657284986104448896881 = (1896921548645977516277861214823754006892197472072487079268114947380502906905227918680159839737354469438946914182865172695556640625 : Int) * 17598265501049999157394630314257398399362620912854882381690455378642557249831295324705954377822705840546928089401412716116310117657284986104448896881 := rfl
  have hBridge19 : (q11EdgeS001G012082F00LogP5 * (q11EdgeS001G012082F00LogY ^ 2)) = q11EdgeS001G012082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F00LogY ^ 2) 5 q11EdgeS001G012082F00LogP5 q11EdgeS001G012082F00LogP6 q11EdgeS001G012082F00LogP5_exact hBridge19
def q11EdgeS001G012082F00LogPositive : QI := ⟨((2344141348615 : Rat) / 1099511627776), ((2344141348617 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082F00LogPositive_exact : logPos q11EdgeS001G012082F00LogArgument q11EdgeS001G012082F00LogK = q11EdgeS001G012082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082F00LogArgument q11EdgeS001G012082F00LogK q11EdgeS001G012082F00LogDown q11EdgeS001G012082F00LogUp q11EdgeS001G012082F00LogY q11EdgeS001G012082F00LogH0 q11EdgeS001G012082F00LogP6 q11EdgeS001G012082F00LogPositive
    q11EdgeS001G012082F00LogDown_exact q11EdgeS001G012082F00LogUp_exact q11EdgeS001G012082F00LogY_exact q11EdgeS001G012082F00LogH0_exact q11EdgeS001G012082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F00LogDown = N3.frac (1158827480861) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082F00LogUp = N3.frac (579413740431) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G012082F00LogY = N3.frac (59315853085) (2258339108637) := rfl
  have hBridge7 : q11EdgeS001G012082F00LogH0 = N3.frac (88585149594613427760241093826846865832411648861692696585182892947867377132394856177916246498497359144930916791181235093733716) (88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791) := rfl
  have hBridge8 : q11EdgeS001G012082F00LogP6 = N3.frac (1896921548645977516277861214823754006892197472072487079268114947380502906905227918680159839737354469438946914182865172695556640625) (17598265501049999157394630314257398399362620912854882381690455378642557249831295324705954377822705840546928089401412716116310117657284986104448896881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1158827480861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1158827480860 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2258339108637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2258339108636 rfl
  have hInt15 : (0 : Int) * 2258339108637 ≤ (59315853085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59315853085 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G012082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59315853085 : Int) * (88585149594613427760241093826846865832411648861692696585182892947867377132394856177916246498497359144930916791181235093733716 : Int) * (200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867 : Int) = (5254503718866837388394721325612949122508035595122771475064189665950983906049421883258984698739515028301203482860065764428755302367113860 : Int) * 2258339108637 * 88564775288127318191032325898815632109158807298075488156997860899351867068614910470498256108475681414419788083910658464822791 := rfl
  have hBridge21 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogH0) = N3.frac (5254503718866837388394721325612949122508035595122771475064189665950983906049421883258984698739515028301203482860065764428755302367113860) (200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5254503718866837388394721325612949122508035595122771475064189665950983906049421883258984698739515028301203482860065764428755302367113860 : Int) * (200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867 : Int) = (10509007437733674776789442651225898245016071190245542950128379331901967812098843766517969397479030056602406965720131528857510604734227720 : Int) * 1 * 200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogH0)) = N3.frac (10509007437733674776789442651225898245016071190245542950128379331901967812098843766517969397479030056602406965720131528857510604734227720) (200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17598265501049999157394630314257398399362620912854882381690455378642557249831295324705954377822705840546928089401412716116310117657284986104448896881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39742851225198523284680190491150192293799171861272830332800298609054255066618249602223550493738517428760203433987323840202664915527617570168604052762355469461197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59315853085 : Int) * (1896921548645977516277861214823754006892197472072487079268114947380502906905227918680159839737354469438946914182865172695556640625 : Int) * (39742851225198523284680190491150192293799171861272830332800298609054255066618249602223550493738517428760203433987323840202664915527617570168604052762355469461197 : Int) = (112517519893255483031750811856505416840997662686260034064428255543714416019405931242872688158178062695808697538784933407972791127608642578125 : Int) * 2258339108637 * 17598265501049999157394630314257398399362620912854882381690455378642557249831295324705954377822705840546928089401412716116310117657284986104448896881 := rfl
  have hBridge31 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogP6) = N3.frac (112517519893255483031750811856505416840997662686260034064428255543714416019405931242872688158178062695808697538784933407972791127608642578125) (39742851225198523284680190491150192293799171861272830332800298609054255066618249602223550493738517428760203433987323840202664915527617570168604052762355469461197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2258339108637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (59315853085 : Int) * (59315853085 : Int) * (5100095529599359687997769 : Int) = (3518370427201304017225 : Int) * 2258339108637 * 2258339108637 := rfl
  have hBridge36 : (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) = N3.frac (3518370427201304017225) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G012082F00LogY ^ 2) = (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogY) := pow_two q11EdgeS001G012082F00LogY
  have hBridge38 : (q11EdgeS001G012082F00LogY ^ 2) = N3.frac (3518370427201304017225) (5100095529599359687997769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5100095529599359687997769 - (3518370427201304017225 : Int) * 1) * (5100095529599359687997769 : Int) = (5096577159172158383980544 : Int) * 1 * 5100095529599359687997769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G012082F00LogY ^ 2)) = N3.frac (5096577159172158383980544) (5100095529599359687997769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39742851225198523284680190491150192293799171861272830332800298609054255066618249602223550493738517428760203433987323840202664915527617570168604052762355469461197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5100095529599359687997769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39715434077493765681493266853673965674750239373306855938511396350989458941722755783456959255350499111967424363168980273069676924128073802793106810570853446582272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5096577159172158383980544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (112517519893255483031750811856505416840997662686260034064428255543714416019405931242872688158178062695808697538784933407972791127608642578125 : Int) * 5100095529599359687997769 * (39715434077493765681493266853673965674750239373306855938511396350989458941722755783456959255350499111967424363168980273069676924128073802793106810570853446582272 : Int) = (112517519893255483031750811856505416840997662686260034064428255543714416019405931242872688158178062695808697538784933407972791127608642578125 : Int) * 39742851225198523284680190491150192293799171861272830332800298609054255066618249602223550493738517428760203433987323840202664915527617570168604052762355469461197 * (5096577159172158383980544 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogP6) / ((1 : Rat) - (q11EdgeS001G012082F00LogY ^ 2))) = N3.frac (112517519893255483031750811856505416840997662686260034064428255543714416019405931242872688158178062695808697538784933407972791127608642578125) (39715434077493765681493266853673965674750239373306855938511396350989458941722755783456959255350499111967424363168980273069676924128073802793106810570853446582272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39715434077493765681493266853673965674750239373306855938511396350989458941722755783456959255350499111967424363168980273069676924128073802793106810570853446582272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19857717038746882840746633426836982837375119686653427969255698175494729470861377891728479627675249555983712181584490136534838462064036901396553405285426723291136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (112517519893255483031750811856505416840997662686260034064428255543714416019405931242872688158178062695808697538784933407972791127608642578125 : Int) * (19857717038746882840746633426836982837375119686653427969255698175494729470861377891728479627675249555983712181584490136534838462064036901396553405285426723291136 : Int) = (112517519893255483031750811856505416840997662686260034064428255543714416019405931242872688158178062695808697538784933407972791127608642578125 : Int) * 1 * 39715434077493765681493266853673965674750239373306855938511396350989458941722755783456959255350499111967424363168980273069676924128073802793106810570853446582272 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogP6) / ((1 : Rat) - (q11EdgeS001G012082F00LogY ^ 2)))) = N3.frac (112517519893255483031750811856505416840997662686260034064428255543714416019405931242872688158178062695808697538784933407972791127608642578125) (19857717038746882840746633426836982837375119686653427969255698175494729470861377891728479627675249555983712181584490136534838462064036901396553405285426723291136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G012082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G012082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G012082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G012082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((579413740431 : Int) * 1099511627776 - (1158827480861 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G012082F00LogUp - q11EdgeS001G012082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1158827480861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1158827480861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1158827480861 : Int) = (1 : Int) * 1099511627776 * (1158827480861 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G012082F00LogUp - q11EdgeS001G012082F00LogDown) / q11EdgeS001G012082F00LogDown) = N3.frac (1) (1158827480861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19857717038746882840746633426836982837375119686653427969255698175494729470861377891728479627675249555983712181584490136534838462064036901396553405285426723291136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((10509007437733674776789442651225898245016071190245542950128379331901967812098843766517969397479030056602406965720131528857510604734227720 : Int) * 19857717038746882840746633426836982837375119686653427969255698175494729470861377891728479627675249555983712181584490136534838462064036901396553405285426723291136 - (112517519893255483031750811856505416840997662686260034064428255543714416019405931242872688158178062695808697538784933407972791127608642578125 : Int) * 200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867) * (1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472 : Int) = (80339950909085662986695016355954429491723594808116377295839736138775766786505597824255709515924686167395364554439987034520334375572434791893749804330377539703895 : Int) * 200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867 * 19857717038746882840746633426836982837375119686653427969255698175494729470861377891728479627675249555983712181584490136534838462064036901396553405285426723291136 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogP6) / ((1 : Rat) - (q11EdgeS001G012082F00LogY ^ 2))))) = N3.frac (80339950909085662986695016355954429491723594808116377295839736138775766786505597824255709515924686167395364554439987034520334375572434791893749804330377539703895) (1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G012082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (729105096809153546684975993092750396002714260040432907883018855816409191730654763061090913453576190858242911330225820786086350240197582916037851432312897536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((80339950909085662986695016355954429491723594808116377295839736138775766786505597824255709515924686167395364554439987034520334375572434791893749804330377539703895 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472) * (729105096809153546684975993092750396002714260040432907883018855816409191730654763061090913453576190858242911330225820786086350240197582916037851432312897536000000000000000000000 : Int) = (1554440500437119250751537508935073009265753017846657741043880664135571218539978620382721105779552337737113145770782733756652134073344173733731531903872292218077056959348774361411 : Int) * 1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogP6) / ((1 : Rat) - (q11EdgeS001G012082F00LogY ^ 2))))) + ((q11EdgeS001G012082F00LogK : Rat) * L2.lo)) = N3.frac (1554440500437119250751537508935073009265753017846657741043880664135571218539978620382721105779552337737113145770782733756652134073344173733731531903872292218077056959348774361411) (729105096809153546684975993092750396002714260040432907883018855816409191730654763061090913453576190858242911330225820786086350240197582916037851432312897536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19857717038746882840746633426836982837375119686653427969255698175494729470861377891728479627675249555983712181584490136534838462064036901396553405285426723291136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((10509007437733674776789442651225898245016071190245542950128379331901967812098843766517969397479030056602406965720131528857510604734227720 : Int) * 19857717038746882840746633426836982837375119686653427969255698175494729470861377891728479627675249555983712181584490136534838462064036901396553405285426723291136 + (112517519893255483031750811856505416840997662686260034064428255543714416019405931242872688158178062695808697538784933407972791127608642578125 : Int) * 200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867) * (1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472 : Int) = (80339950909085663004022714419515773878613219834018211489353376192459812032427549177987729582913199578797758530799408689674873796545314536721559637982108496735145 : Int) * 200009295680825652612505218157184184471399417157413848290013199097358010646757511030152589985277910746231971619953230598591640647102545867 * 19857717038746882840746633426836982837375119686653427969255698175494729470861377891728479627675249555983712181584490136534838462064036901396553405285426723291136 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogP6) / ((1 : Rat) - (q11EdgeS001G012082F00LogY ^ 2))))) = N3.frac (80339950909085663004022714419515773878613219834018211489353376192459812032427549177987729582913199578797758530799408689674873796545314536721559637982108496735145) (1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1158827480861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((80339950909085663004022714419515773878613219834018211489353376192459812032427549177987729582913199578797758530799408689674873796545314536721559637982108496735145 : Int) * 1158827480861 + (1 : Int) * 1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472) * (1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472 : Int) = (80339950910405138281608849816249572594949017276198960101005810771418832392411916859111226519847903671792009919921364437520965469843998850687572635087421723945897 : Int) * 1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472 * 1158827480861 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogP6) / ((1 : Rat) - (q11EdgeS001G012082F00LogY ^ 2))))) + ((q11EdgeS001G012082F00LogUp - q11EdgeS001G012082F00LogDown) / q11EdgeS001G012082F00LogDown)) = N3.frac (80339950910405138281608849816249572594949017276198960101005810771418832392411916859111226519847903671792009919921364437520965469843998850687572635087421723945897) (1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G012082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (729105096809153546684975993092750396002714260040432907883018855816409191730654763061090913453576190858242911330225820786086350240197582916037851432312897536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((80339950910405138281608849816249572594949017276198960101005810771418832392411916859111226519847903671792009919921364437520965469843998850687572635087421723945897 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472) * (729105096809153546684975993092750396002714260040432907883018855816409191730654763061090913453576190858242911330225820786086350240197582916037851432312897536000000000000000000000 : Int) = (1554440500437748425603670766846872284205975707851808500664833140293837289605311216834191862077470750802730670947534042221862509195518237073123893790609084166617079731480185710269 : Int) * 1529044211983509978737490773866447678477884215872313953632688759513094169256326097663092931330994215810745837982005740513182561578930841407534612206977857693417472 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogP6) / ((1 : Rat) - (q11EdgeS001G012082F00LogY ^ 2))))) + ((q11EdgeS001G012082F00LogUp - q11EdgeS001G012082F00LogDown) / q11EdgeS001G012082F00LogDown)) + ((q11EdgeS001G012082F00LogK : Rat) * L2.hi)) = N3.frac (1554440500437748425603670766846872284205975707851808500664833140293837289605311216834191862077470750802730670947534042221862509195518237073123893790609084166617079731480185710269) (729105096809153546684975993092750396002714260040432907883018855816409191730654763061090913453576190858242911330225820786086350240197582916037851432312897536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (729105096809153546684975993092750396002714260040432907883018855816409191730654763061090913453576190858242911330225820786086350240197582916037851432312897536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344141348615 : Int) * 729105096809153546684975993092750396002714260040432907883018855816409191730654763061090913453576190858242911330225820786086350240197582916037851432312897536000000000000000000000 ≤ (1554440500437119250751537508935073009265753017846657741043880664135571218539978620382721105779552337737113145770782733756652134073344173733731531903872292218077056959348774361411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277698723318530776583430649812920491290830102982429136642174890288560910245515623717933048823214818621874624420054923266854632996646873275735355624891957333039959025543530151936 rfl
  have hInt114 : (1554440500437119250751537508935073009265753017846657741043880664135571218539978620382721105779552337737113145770782733756652134073344173733731531903872292218077056959348774361411 : Int) * 1099511627776 < ((2344141348615 : Int)+1) * 729105096809153546684975993092750396002714260040432907883018855816409191730654763061090913453576190858242911330225820786086350240197582916037851432312897536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451406373490622770101545343279829904711884157058003771240843965527848281485139139343157864630361372236368286910170897519231717243550709640302495807420940202960040974456469848063 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogP6) / ((1 : Rat) - (q11EdgeS001G012082F00LogY ^ 2))))) + ((q11EdgeS001G012082F00LogK : Rat) * L2.lo))) = N3.frac (2344141348615) 1099511627776 := root129_rdn_cert (2344141348615 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (729105096809153546684975993092750396002714260040432907883018855816409191730654763061090913453576190858242911330225820786086350240197582916037851432312897536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344141348617 : Int)-1) * 729105096809153546684975993092750396002714260040432907883018855816409191730654763061090913453576190858242911330225820786086350240197582916037851432312897536000000000000000000000 < (1554440500437748425603670766846872284205975707851808500664833140293837289605311216834191862077470750802730670947534042221862509195518237073123893790609084166617079731480185710269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240378692334139742566906083220985078780873378058346045072114829228089285703993507042920085589510033486124995211176919345947537059871451186930164400070324667355980188642908831743 rfl
  have hInt118 : (1554440500437748425603670766846872284205975707851808500664833140293837289605311216834191862077470750802730670947534042221862509195518237073123893790609084166617079731480185710269 : Int) * 1099511627776 ≤ (2344141348617 : Int) * 729105096809153546684975993092750396002714260040432907883018855816409191730654763061090913453576190858242911330225820786086350240197582916037851432312897536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488726404475013804118069909871765317221840881982086862810904026588319906026661256018170827864066157372117916119048901440138813180326131729107687032242572868644019811357091168256 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogP6) / ((1 : Rat) - (q11EdgeS001G012082F00LogY ^ 2))))) + ((q11EdgeS001G012082F00LogUp - q11EdgeS001G012082F00LogDown) / q11EdgeS001G012082F00LogDown)) + ((q11EdgeS001G012082F00LogK : Rat) * L2.hi))) = N3.frac (2344141348617) 1099511627776 := root129_rup_cert (2344141348617 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G012082F00LogPositive.lo = N3.frac (2344141348615) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G012082F00LogPositive.hi = N3.frac (2344141348617) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344141348615 : Int) * 1099511627776 = (2344141348615 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogP6) / ((1 : Rat) - (q11EdgeS001G012082F00LogY ^ 2))))) + ((q11EdgeS001G012082F00LogK : Rat) * L2.lo))) = q11EdgeS001G012082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344141348617 : Int) * 1099511627776 = (2344141348617 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G012082F00LogY * q11EdgeS001G012082F00LogP6) / ((1 : Rat) - (q11EdgeS001G012082F00LogY ^ 2))))) + ((q11EdgeS001G012082F00LogUp - q11EdgeS001G012082F00LogDown) / q11EdgeS001G012082F00LogDown)) + ((q11EdgeS001G012082F00LogK : Rat) * L2.hi))) = q11EdgeS001G012082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G012082F00LogValue : QI := ⟨((2344141348615 : Rat) / 1099511627776), ((2344141348617 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082F00LogValue_exact : logI q11EdgeS001G012082F00LogArgument = q11EdgeS001G012082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082F00LogArgument q11EdgeS001G012082F00LogK q11EdgeS001G012082F00LogPositive q11EdgeS001G012082F00LogValue q11EdgeS001G012082F00LogK_exact q11EdgeS001G012082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F00LogArgument = N3.frac (211474346972143299560536744487547442824908841) (25081225129749536167070217430032246025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt7 : (0 : Int) * 25081225129749536167070217430032246025000000 < (211474346972143299560536744487547442824908841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211474346972143299560536744487547442824908840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082F00LogPositive.lo = N3.frac (2344141348615) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G012082F00LogPositive.hi = N3.frac (2344141348617) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G012082F00LogValue.lo = N3.frac (2344141348615) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G012082F00LogValue.hi = N3.frac (2344141348617) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2344141348615 : Int) * 1099511627776 = (2344141348615 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G012082F00LogPositive.lo = q11EdgeS001G012082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2344141348617 : Int) * 1099511627776 = (2344141348617 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G012082F00LogPositive.hi = q11EdgeS001G012082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082F00AtanMagnitude : Rat := ((692135188141285706201 : Rat) / 21966973850000000000)
def q11EdgeS001G012082F00AtanReduced : Rat := ((21966973850000000000 : Rat) / 692135188141285706201)
def q11EdgeS001G012082F00AtanRatio : Rat := ((21966973850000000000 : Rat) / 692135188141285706201)
def q11EdgeS001G012082F00AtanDown : Rat := ((17448139893 : Rat) / 549755813888)
def q11EdgeS001G012082F00AtanUp : Rat := ((34896279787 : Rat) / 1099511627776)
def q11EdgeS001G012082F00AtanIndex : Nat := 0
theorem q11EdgeS001G012082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082F00AtanArgument = q11EdgeS001G012082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082F00AtanArgument = N3.frac (692135188141285706201) (21966973850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21966973850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21966973849999999999 rfl
  have hInt5 : (0 : Int) * 21966973850000000000 ≤ (692135188141285706201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 692135188141285706201 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082F00AtanMagnitude = N3.frac (692135188141285706201) (21966973850000000000) := rfl
  have hInt8 : (21966973850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21966973850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (692135188141285706201 : Int) * 21966973850000000000 = (692135188141285706201 : Int) * 21966973850000000000 := rfl
  have hBridge11 : q11EdgeS001G012082F00AtanArgument = q11EdgeS001G012082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082F00AtanMagnitude = q11EdgeS001G012082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G012082F00AtanMagnitude = N3.frac (692135188141285706201) (21966973850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21966973850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21966973849999999999 rfl
  have hInt5 : (1 : Int) * 21966973850000000000 < (692135188141285706201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670168214291285706200 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21966973850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (692135188141285706201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (692135188141285706201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21966973850000000000 * (692135188141285706201 : Int) = (21966973850000000000 : Int) * 1 * (692135188141285706201 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082F00AtanMagnitude) = N3.frac (21966973850000000000) (692135188141285706201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082F00AtanReduced = N3.frac (21966973850000000000) (692135188141285706201) := rfl
  have hInt14 : (692135188141285706201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (692135188141285706201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21966973850000000000 : Int) * 692135188141285706201 = (21966973850000000000 : Int) * 692135188141285706201 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082F00AtanMagnitude) = q11EdgeS001G012082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082F00AtanIndex_exact : atIdx q11EdgeS001G012082F00AtanReduced = q11EdgeS001G012082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G012082F00AtanReduced = N3.frac (21966973850000000000) (692135188141285706201) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (692135188141285706201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692135188141285706200 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21966973850000000000 : Int) * 8 < (1 : Int) * 692135188141285706201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516399397341285706200 rfl
  have hBridge13 : q11EdgeS001G012082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082F00AtanIndex]
theorem q11EdgeS001G012082F00AtanRatio_exact : (q11EdgeS001G012082F00AtanReduced - (q11EdgeS001G012082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082F00AtanReduced * ((q11EdgeS001G012082F00AtanIndex : Rat) / 4)) = q11EdgeS001G012082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G012082F00AtanReduced = N3.frac (21966973850000000000) (692135188141285706201) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (692135188141285706201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (692135188141285706201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21966973850000000000 : Int) * 1 - (0 : Int) * 692135188141285706201) * (692135188141285706201 : Int) = (21966973850000000000 : Int) * 692135188141285706201 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082F00AtanReduced - ((q11EdgeS001G012082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21966973850000000000) (692135188141285706201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (692135188141285706201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21966973850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 692135188141285706201 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082F00AtanReduced * ((q11EdgeS001G012082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082F00AtanReduced * ((q11EdgeS001G012082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (692135188141285706201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (692135188141285706201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21966973850000000000 : Int) * 1 * (692135188141285706201 : Int) = (21966973850000000000 : Int) * 692135188141285706201 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082F00AtanReduced - ((q11EdgeS001G012082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082F00AtanReduced * ((q11EdgeS001G012082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21966973850000000000) (692135188141285706201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082F00AtanRatio = N3.frac (21966973850000000000) (692135188141285706201) := rfl
  have hInt35 : (692135188141285706201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (692135188141285706201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21966973850000000000 : Int) * 692135188141285706201 = (21966973850000000000 : Int) * 692135188141285706201 := rfl
  have hBridge38 : ((q11EdgeS001G012082F00AtanReduced - ((q11EdgeS001G012082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082F00AtanReduced * ((q11EdgeS001G012082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082F00AtanDown_exact : rdn q11EdgeS001G012082F00AtanRatio = q11EdgeS001G012082F00AtanDown := by
  have hBridge1 : q11EdgeS001G012082F00AtanRatio = N3.frac (21966973850000000000) (692135188141285706201) := rfl
  have hInt2 : 0 < (692135188141285706201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34896279786 : Int) * 692135188141285706201 ≤ (21966973850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12270356247308847014 rfl
  have hInt4 : (21966973850000000000 : Int) * 1099511627776 < ((34896279786 : Int)+1) * 692135188141285706201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 679864831893976859186 rfl
  have hBridge5 : (rdn q11EdgeS001G012082F00AtanRatio) = N3.frac (34896279786) 1099511627776 := root129_rdn_cert (34896279786 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34896279786 : Int) * 549755813888 = (17448139893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082F00AtanRatio) = q11EdgeS001G012082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082F00AtanUp_exact : rup q11EdgeS001G012082F00AtanRatio = q11EdgeS001G012082F00AtanUp := by
  have hBridge1 : q11EdgeS001G012082F00AtanRatio = N3.frac (21966973850000000000) (692135188141285706201) := rfl
  have hInt2 : 0 < (692135188141285706201 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34896279787 : Int)-1) * 692135188141285706201 < (21966973850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12270356247308847013 rfl
  have hInt4 : (21966973850000000000 : Int) * 1099511627776 ≤ (34896279787 : Int) * 692135188141285706201 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 679864831893976859187 rfl
  have hBridge5 : (rup q11EdgeS001G012082F00AtanRatio) = N3.frac (34896279787) 1099511627776 := root129_rup_cert (34896279787 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082F00AtanUp = N3.frac (34896279787) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34896279787 : Int) * 1099511627776 = (34896279787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082F00AtanRatio) = q11EdgeS001G012082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082F00AtanH0 : Rat := ((970539645475597119643543933014057988867133734291197979264582363525285638735950565398973582259887145512886094801723674453 : Rat) / (385 * 2 ^ 390))
def q11EdgeS001G012082F00AtanH1 : Rat := ((3210384185509732292771102801752764456748263494143142820478814720857962676028952953793908073983689 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS001G012082F00AtanH2 : Rat := ((2124209604490064871854590408008796151747750613824759641826152856313077093 : Rat) / (385 * 2 ^ 234))
def q11EdgeS001G012082F00AtanH3 : Rat := ((1003995822516977077581840660648379710339844904535 : Rat) / (77 * 2 ^ 156))
def q11EdgeS001G012082F00AtanH4 : Rat := ((3321806065668698947978943 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G012082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082F00AtanP1 : Rat := ((304437585725698051449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G012082F00AtanP2 : Rat := ((92682243602491749971316283206875450999601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G012082F00AtanP3 : Rat := ((28215958481983611929941157605959546063018920153628524976471849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G012082F00AtanP4 : Rat := ((8589998279191622915669866363571994186993986188731886844857607832454314390102159201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G012082F00AtanP5 : Rat := ((2615118337504998445836816605784187952532911141749580559385668040995798665628945666648347369213286732249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G012082F00AtanP6 : Rat := ((796140313057022934115239459994386388497965280781749499873454306671672666758102866093078077663394355212594732339023889478801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G012082F00AtanH6_exact : hsum (-q11EdgeS001G012082F00AtanDown ^ 2) 6 0 = q11EdgeS001G012082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17448139893 : Int) * (17448139893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00AtanDown ^ 2) = (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) := pow_two q11EdgeS001G012082F00AtanDown
  have hBridge8 : (q11EdgeS001G012082F00AtanDown ^ 2) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F00AtanDown ^ 2)) = N3.frac (-304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082F00AtanH5_exact : hsum (-q11EdgeS001G012082F00AtanDown ^ 2) 5 1 = q11EdgeS001G012082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17448139893 : Int) * (17448139893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00AtanDown ^ 2) = (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) := pow_two q11EdgeS001G012082F00AtanDown
  have hBridge8 : (q11EdgeS001G012082F00AtanDown ^ 2) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F00AtanDown ^ 2)) = N3.frac (-304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-304437585725698051449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH6)) = q11EdgeS001G012082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F00AtanDown ^ 2) 5 0 q11EdgeS001G012082F00AtanH6 q11EdgeS001G012082F00AtanH5 q11EdgeS001G012082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_18ef827acdc34d56 : q11EdgeS001G012082F00AtanH4 = N3.frac (3321806065668698947978943) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanH4_exact : hsum (-q11EdgeS001G012082F00AtanDown ^ 2) 4 2 = q11EdgeS001G012082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17448139893 : Int) * (17448139893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00AtanDown ^ 2) = (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) := pow_two q11EdgeS001G012082F00AtanDown
  have hBridge8 : (q11EdgeS001G012082F00AtanDown ^ 2) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F00AtanDown ^ 2)) = N3.frac (-304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F00AtanH4 = N3.frac (3321806065668698947978943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_18ef827acdc34d56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-304437585725698051449 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-304437585725698051449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH5) = N3.frac (-304437585725698051449) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-304437585725698051449 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321806065668698947978943 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH5)) = N3.frac (3321806065668698947978943) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321806065668698947978943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321806065668698947978943 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH5)) = q11EdgeS001G012082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F00AtanDown ^ 2) 4 1 q11EdgeS001G012082F00AtanH5 q11EdgeS001G012082F00AtanH4 q11EdgeS001G012082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_19c88aa51ee59e75 : q11EdgeS001G012082F00AtanH3 = N3.frac (1003995822516977077581840660648379710339844904535) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanH3_exact : hsum (-q11EdgeS001G012082F00AtanDown ^ 2) 3 3 = q11EdgeS001G012082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17448139893 : Int) * (17448139893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00AtanDown ^ 2) = (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) := pow_two q11EdgeS001G012082F00AtanDown
  have hBridge8 : (q11EdgeS001G012082F00AtanDown ^ 2) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F00AtanDown ^ 2)) = N3.frac (-304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F00AtanH3 = N3.frac (1003995822516977077581840660648379710339844904535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_19c88aa51ee59e75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F00AtanH4 = N3.frac (3321806065668698947978943) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_18ef827acdc34d56
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-304437585725698051449 : Int) * (3321806065668698947978943 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-112364735431239811884665977723552239086959823 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH4) = N3.frac (-112364735431239811884665977723552239086959823) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-112364735431239811884665977723552239086959823 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1003995822516977077581840660648379710339844904535 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH4)) = N3.frac (1003995822516977077581840660648379710339844904535) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1003995822516977077581840660648379710339844904535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1003995822516977077581840660648379710339844904535 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH4)) = q11EdgeS001G012082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F00AtanDown ^ 2) 3 2 q11EdgeS001G012082F00AtanH4 q11EdgeS001G012082F00AtanH3 q11EdgeS001G012082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5bd5f6762ae084be : q11EdgeS001G012082F00AtanH2 = N3.frac (2124209604490064871854590408008796151747750613824759641826152856313077093) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanH2_exact : hsum (-q11EdgeS001G012082F00AtanDown ^ 2) 2 4 = q11EdgeS001G012082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17448139893 : Int) * (17448139893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00AtanDown ^ 2) = (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) := pow_two q11EdgeS001G012082F00AtanDown
  have hBridge8 : (q11EdgeS001G012082F00AtanDown ^ 2) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F00AtanDown ^ 2)) = N3.frac (-304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F00AtanH2 = N3.frac (2124209604490064871854590408008796151747750613824759641826152856313077093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5bd5f6762ae084be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F00AtanH3 = N3.frac (1003995822516977077581840660648379710339844904535) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_19c88aa51ee59e75
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-304437585725698051449 : Int) * (1003995822516977077581840660648379710339844904535 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-305654064285754935062879514505537521438189920743883432780920923421215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH3) = N3.frac (-305654064285754935062879514505537521438189920743883432780920923421215) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-305654064285754935062879514505537521438189920743883432780920923421215 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2124209604490064871854590408008796151747750613824759641826152856313077093 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH3)) = N3.frac (2124209604490064871854590408008796151747750613824759641826152856313077093) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2124209604490064871854590408008796151747750613824759641826152856313077093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2124209604490064871854590408008796151747750613824759641826152856313077093 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH3)) = q11EdgeS001G012082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F00AtanDown ^ 2) 2 3 q11EdgeS001G012082F00AtanH3 q11EdgeS001G012082F00AtanH2 q11EdgeS001G012082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ed2296ebb2359e7c : q11EdgeS001G012082F00AtanH1 = N3.frac (3210384185509732292771102801752764456748263494143142820478814720857962676028952953793908073983689) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanH1_exact : hsum (-q11EdgeS001G012082F00AtanDown ^ 2) 1 5 = q11EdgeS001G012082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17448139893 : Int) * (17448139893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00AtanDown ^ 2) = (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) := pow_two q11EdgeS001G012082F00AtanDown
  have hBridge8 : (q11EdgeS001G012082F00AtanDown ^ 2) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F00AtanDown ^ 2)) = N3.frac (-304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F00AtanH1 = N3.frac (3210384185509732292771102801752764456748263494143142820478814720857962676028952953793908073983689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ed2296ebb2359e7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F00AtanH2 = N3.frac (2124209604490064871854590408008796151747750613824759641826152856313077093) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5bd5f6762ae084be
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-304437585725698051449 : Int) * (2124209604490064871854590408008796151747750613824759641826152856313077093 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-646689243566295276928437013762842701153367977430669774784440718640819481946166129687417357757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH2) = N3.frac (-646689243566295276928437013762842701153367977430669774784440718640819481946166129687417357757) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-646689243566295276928437013762842701153367977430669774784440718640819481946166129687417357757 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3210384185509732292771102801752764456748263494143142820478814720857962676028952953793908073983689 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH2)) = N3.frac (3210384185509732292771102801752764456748263494143142820478814720857962676028952953793908073983689) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3210384185509732292771102801752764456748263494143142820478814720857962676028952953793908073983689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3210384185509732292771102801752764456748263494143142820478814720857962676028952953793908073983689 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH2)) = q11EdgeS001G012082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F00AtanDown ^ 2) 1 4 q11EdgeS001G012082F00AtanH2 q11EdgeS001G012082F00AtanH1 q11EdgeS001G012082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_38a67e8b8f0009e0 : q11EdgeS001G012082F00AtanH0 = N3.frac (970539645475597119643543933014057988867133734291197979264582363525285638735950565398973582259887145512886094801723674453) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanH0_exact : hsum (-q11EdgeS001G012082F00AtanDown ^ 2) 0 6 = q11EdgeS001G012082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (17448139893 : Int) * (17448139893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F00AtanDown ^ 2) = (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) := pow_two q11EdgeS001G012082F00AtanDown
  have hBridge8 : (q11EdgeS001G012082F00AtanDown ^ 2) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F00AtanDown ^ 2)) = N3.frac (-304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F00AtanH0 = N3.frac (970539645475597119643543933014057988867133734291197979264582363525285638735950565398973582259887145512886094801723674453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_38a67e8b8f0009e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F00AtanH1 = N3.frac (3210384185509732292771102801752764456748263494143142820478814720857962676028952953793908073983689) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ed2296ebb2359e7c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-304437585725698051449 : Int) * (3210384185509732292771102801752764456748263494143142820478814720857962676028952953793908073983689 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-325787203562848147011615053480655290031041333070626633663585955328945713740704066273938260477175876589218879436271787 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH1) = N3.frac (-325787203562848147011615053480655290031041333070626633663585955328945713740704066273938260477175876589218879436271787) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-325787203562848147011615053480655290031041333070626633663585955328945713740704066273938260477175876589218879436271787 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970539645475597119643543933014057988867133734291197979264582363525285638735950565398973582259887145512886094801723674453 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH1)) = N3.frac (970539645475597119643543933014057988867133734291197979264582363525285638735950565398973582259887145512886094801723674453) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970539645475597119643543933014057988867133734291197979264582363525285638735950565398973582259887145512886094801723674453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970539645475597119643543933014057988867133734291197979264582363525285638735950565398973582259887145512886094801723674453 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082F00AtanDown ^ 2)) * q11EdgeS001G012082F00AtanH1)) = q11EdgeS001G012082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F00AtanDown ^ 2) 0 5 q11EdgeS001G012082F00AtanH1 q11EdgeS001G012082F00AtanH0 q11EdgeS001G012082F00AtanH1_exact hBridge33
theorem q11EdgeS001G012082F00AtanP0_exact : (q11EdgeS001G012082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G012082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_de5083b925f68def : q11EdgeS001G012082F00AtanP1 = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanP1_exact : (q11EdgeS001G012082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G012082F00AtanP1 = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_de5083b925f68def
  have hBridge2 : q11EdgeS001G012082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17448139893 : Int) * (17448139893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F00AtanDown ^ 2) = (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) := pow_two q11EdgeS001G012082F00AtanDown
  have hBridge10 : (q11EdgeS001G012082F00AtanDown ^ 2) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (304437585725698051449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F00AtanP0 * (q11EdgeS001G012082F00AtanDown ^ 2)) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304437585725698051449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (304437585725698051449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F00AtanP0 * (q11EdgeS001G012082F00AtanDown ^ 2)) = q11EdgeS001G012082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F00AtanDown ^ 2) 0 q11EdgeS001G012082F00AtanP0 q11EdgeS001G012082F00AtanP1 q11EdgeS001G012082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e3e2c5d61c7be9bb : q11EdgeS001G012082F00AtanP2 = N3.frac (92682243602491749971316283206875450999601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanP2_exact : (q11EdgeS001G012082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G012082F00AtanP2 = N3.frac (92682243602491749971316283206875450999601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e3e2c5d61c7be9bb
  have hBridge2 : q11EdgeS001G012082F00AtanP1 = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_de5083b925f68def
  have hBridge3 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17448139893 : Int) * (17448139893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F00AtanDown ^ 2) = (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) := pow_two q11EdgeS001G012082F00AtanDown
  have hBridge10 : (q11EdgeS001G012082F00AtanDown ^ 2) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304437585725698051449 : Int) * (304437585725698051449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (92682243602491749971316283206875450999601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F00AtanP1 * (q11EdgeS001G012082F00AtanDown ^ 2)) = N3.frac (92682243602491749971316283206875450999601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92682243602491749971316283206875450999601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (92682243602491749971316283206875450999601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F00AtanP1 * (q11EdgeS001G012082F00AtanDown ^ 2)) = q11EdgeS001G012082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F00AtanDown ^ 2) 1 q11EdgeS001G012082F00AtanP1 q11EdgeS001G012082F00AtanP2 q11EdgeS001G012082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6d63ff264ceb7b11 : q11EdgeS001G012082F00AtanP3 = N3.frac (28215958481983611929941157605959546063018920153628524976471849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanP3_exact : (q11EdgeS001G012082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G012082F00AtanP3 = N3.frac (28215958481983611929941157605959546063018920153628524976471849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6d63ff264ceb7b11
  have hBridge2 : q11EdgeS001G012082F00AtanP2 = N3.frac (92682243602491749971316283206875450999601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e3e2c5d61c7be9bb
  have hBridge3 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17448139893 : Int) * (17448139893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F00AtanDown ^ 2) = (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) := pow_two q11EdgeS001G012082F00AtanDown
  have hBridge10 : (q11EdgeS001G012082F00AtanDown ^ 2) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92682243602491749971316283206875450999601 : Int) * (304437585725698051449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (28215958481983611929941157605959546063018920153628524976471849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F00AtanP2 * (q11EdgeS001G012082F00AtanDown ^ 2)) = N3.frac (28215958481983611929941157605959546063018920153628524976471849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28215958481983611929941157605959546063018920153628524976471849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (28215958481983611929941157605959546063018920153628524976471849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F00AtanP2 * (q11EdgeS001G012082F00AtanDown ^ 2)) = q11EdgeS001G012082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F00AtanDown ^ 2) 2 q11EdgeS001G012082F00AtanP2 q11EdgeS001G012082F00AtanP3 q11EdgeS001G012082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_54d3d5cfa1885e2e : q11EdgeS001G012082F00AtanP4 = N3.frac (8589998279191622915669866363571994186993986188731886844857607832454314390102159201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanP4_exact : (q11EdgeS001G012082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G012082F00AtanP4 = N3.frac (8589998279191622915669866363571994186993986188731886844857607832454314390102159201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_54d3d5cfa1885e2e
  have hBridge2 : q11EdgeS001G012082F00AtanP3 = N3.frac (28215958481983611929941157605959546063018920153628524976471849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6d63ff264ceb7b11
  have hBridge3 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17448139893 : Int) * (17448139893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F00AtanDown ^ 2) = (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) := pow_two q11EdgeS001G012082F00AtanDown
  have hBridge10 : (q11EdgeS001G012082F00AtanDown ^ 2) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28215958481983611929941157605959546063018920153628524976471849 : Int) * (304437585725698051449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (8589998279191622915669866363571994186993986188731886844857607832454314390102159201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F00AtanP3 * (q11EdgeS001G012082F00AtanDown ^ 2)) = N3.frac (8589998279191622915669866363571994186993986188731886844857607832454314390102159201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8589998279191622915669866363571994186993986188731886844857607832454314390102159201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (8589998279191622915669866363571994186993986188731886844857607832454314390102159201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F00AtanP3 * (q11EdgeS001G012082F00AtanDown ^ 2)) = q11EdgeS001G012082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F00AtanDown ^ 2) 3 q11EdgeS001G012082F00AtanP3 q11EdgeS001G012082F00AtanP4 q11EdgeS001G012082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_de109de51ca6a6e7 : q11EdgeS001G012082F00AtanP5 = N3.frac (2615118337504998445836816605784187952532911141749580559385668040995798665628945666648347369213286732249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanP5_exact : (q11EdgeS001G012082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G012082F00AtanP5 = N3.frac (2615118337504998445836816605784187952532911141749580559385668040995798665628945666648347369213286732249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_de109de51ca6a6e7
  have hBridge2 : q11EdgeS001G012082F00AtanP4 = N3.frac (8589998279191622915669866363571994186993986188731886844857607832454314390102159201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_54d3d5cfa1885e2e
  have hBridge3 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17448139893 : Int) * (17448139893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F00AtanDown ^ 2) = (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) := pow_two q11EdgeS001G012082F00AtanDown
  have hBridge10 : (q11EdgeS001G012082F00AtanDown ^ 2) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8589998279191622915669866363571994186993986188731886844857607832454314390102159201 : Int) * (304437585725698051449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2615118337504998445836816605784187952532911141749580559385668040995798665628945666648347369213286732249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F00AtanP4 * (q11EdgeS001G012082F00AtanDown ^ 2)) = N3.frac (2615118337504998445836816605784187952532911141749580559385668040995798665628945666648347369213286732249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2615118337504998445836816605784187952532911141749580559385668040995798665628945666648347369213286732249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2615118337504998445836816605784187952532911141749580559385668040995798665628945666648347369213286732249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F00AtanP4 * (q11EdgeS001G012082F00AtanDown ^ 2)) = q11EdgeS001G012082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F00AtanDown ^ 2) 4 q11EdgeS001G012082F00AtanP4 q11EdgeS001G012082F00AtanP5 q11EdgeS001G012082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_22890e3494602f3f : q11EdgeS001G012082F00AtanP6 = N3.frac (796140313057022934115239459994386388497965280781749499873454306671672666758102866093078077663394355212594732339023889478801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanP6_exact : (q11EdgeS001G012082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G012082F00AtanP6 = N3.frac (796140313057022934115239459994386388497965280781749499873454306671672666758102866093078077663394355212594732339023889478801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_22890e3494602f3f
  have hBridge2 : q11EdgeS001G012082F00AtanP5 = N3.frac (2615118337504998445836816605784187952532911141749580559385668040995798665628945666648347369213286732249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_de109de51ca6a6e7
  have hBridge3 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (17448139893 : Int) * (17448139893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (304437585725698051449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F00AtanDown ^ 2) = (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanDown) := pow_two q11EdgeS001G012082F00AtanDown
  have hBridge10 : (q11EdgeS001G012082F00AtanDown ^ 2) = N3.frac (304437585725698051449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2615118337504998445836816605784187952532911141749580559385668040995798665628945666648347369213286732249 : Int) * (304437585725698051449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (796140313057022934115239459994386388497965280781749499873454306671672666758102866093078077663394355212594732339023889478801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F00AtanP5 * (q11EdgeS001G012082F00AtanDown ^ 2)) = N3.frac (796140313057022934115239459994386388497965280781749499873454306671672666758102866093078077663394355212594732339023889478801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (796140313057022934115239459994386388497965280781749499873454306671672666758102866093078077663394355212594732339023889478801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (796140313057022934115239459994386388497965280781749499873454306671672666758102866093078077663394355212594732339023889478801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F00AtanP5 * (q11EdgeS001G012082F00AtanDown ^ 2)) = q11EdgeS001G012082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F00AtanDown ^ 2) 5 q11EdgeS001G012082F00AtanP5 q11EdgeS001G012082F00AtanP6 q11EdgeS001G012082F00AtanP5_exact hBridge19
def q11EdgeS001G012082F00AtanSeries : QI := ⟨((66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283 : Rat) / (5005 * 2 ^ 507)), ((66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G012082F00AtanShifted : QI := ⟨((66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283 : Rat) / (5005 * 2 ^ 507)), ((66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS001G012082F00AtanPositive : QI := ⟨((61560204690154256893241889873289408386250900900812291249364592075983826059437607351585218520260300365082880161386496481090766685465800323087701640043609258241994004264719 : Rat) / (95462799072265625 * 2 ^ 507)), ((61560204690190635171796890503033786107152469988613768698066047767929605500525107404924889996724430675209907523372578768456896043441205558264767555707245090857434791381233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS001G012082F00AtanValue : QI := ⟨((423056064079 : Rat) / 274877906944), ((846112128159 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_58d3d047dc0b479e : q11EdgeS001G012082F00AtanSeries.lo = N3.frac (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f146fa184282d041 : q11EdgeS001G012082F00AtanSeries.hi = N3.frac (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanSeries_exact : atser q11EdgeS001G012082F00AtanRatio = q11EdgeS001G012082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082F00AtanRatio q11EdgeS001G012082F00AtanDown q11EdgeS001G012082F00AtanUp q11EdgeS001G012082F00AtanH0 q11EdgeS001G012082F00AtanP6 q11EdgeS001G012082F00AtanSeries
    q11EdgeS001G012082F00AtanDown_exact q11EdgeS001G012082F00AtanUp_exact q11EdgeS001G012082F00AtanH0_exact q11EdgeS001G012082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F00AtanDown = N3.frac (17448139893) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G012082F00AtanUp = N3.frac (34896279787) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082F00AtanH0 = N3.frac (970539645475597119643543933014057988867133734291197979264582363525285638735950565398973582259887145512886094801723674453) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_38a67e8b8f0009e0
  have hBridge7 : q11EdgeS001G012082F00AtanP6 = N3.frac (796140313057022934115239459994386388497965280781749499873454306671672666758102866093078077663394355212594732339023889478801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_22890e3494602f3f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (17448139893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17448139893 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (17448139893 : Int) * (970539645475597119643543933014057988867133734291197979264582363525285638735950565398973582259887145512886094801723674453 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (16934111505960843061248412837520704925367985985852313540767346339009764467448725153413736421881853997301283816274934769385934253529 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanH0) = N3.frac (16934111505960843061248412837520704925367985985852313540767346339009764467448725153413736421881853997301283816274934769385934253529) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (17448139893 : Int) * (796140313057022934115239459994386388497965280781749499873454306671672666758102866093078077663394355212594732339023889478801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13891167556675750640552020281175830701207544364936989675074816539950667909899749598876272658042423274975886645366179926695090705908293 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanP6) = N3.frac (13891167556675750640552020281175830701207544364936989675074816539950667909899749598876272658042423274975886645366179926695090705908293) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13891167556675750640552020281175830701207544364936989675074816539950667909899749598876272658042423274975886645366179926695090705908293 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13891167556675750640552020281175830701207544364936989675074816539950667909899749598876272658042423274975886645366179926695090705908293 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanP6) / (13 : Rat)) = N3.frac (13891167556675750640552020281175830701207544364936989675074816539950667909899749598876272658042423274975886645366179926695090705908293) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((16934111505960843061248412837520704925367985985852313540767346339009764467448725153413736421881853997301283816274934769385934253529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13891167556675750640552020281175830701207544364936989675074816539950667909899749598876272658042423274975886645366179926695090705908293 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanH0) - ((q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanP6) / (13 : Rat))) = N3.frac (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((16934111505960843061248412837520704925367985985852313540767346339009764467448725153413736421881853997301283816274934769385934253529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13891167556675750640552020281175830701207544364936989675074816539950667909899749598876272658042423274975886645366179926695090705908293 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (66534275053315012322232249193696598450984108740223998271185104874431143801596193794612101079873297507885658620284962253921285637654312336648191349789501893 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanH0) + ((q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanP6) / (13 : Rat))) = N3.frac (66534275053315012322232249193696598450984108740223998271185104874431143801596193794612101079873297507885658620284962253921285637654312336648191349789501893) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34896279787 : Int) * 549755813888 - (17448139893 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G012082F00AtanUp - q11EdgeS001G012082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((66534275053315012322232249193696598450984108740223998271185104874431143801596193794612101079873297507885658620284962253921285637654312336648191349789501893 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanH0) + ((q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G012082F00AtanUp - q11EdgeS001G012082F00AtanDown)) = N3.frac (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082F00AtanSeries.lo = N3.frac (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58d3d047dc0b479e
  have hBridge52 : q11EdgeS001G012082F00AtanSeries.hi = N3.frac (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f146fa184282d041
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanH0) - ((q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanP6) / (13 : Rat))) = q11EdgeS001G012082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanH0) + ((q11EdgeS001G012082F00AtanDown * q11EdgeS001G012082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G012082F00AtanUp - q11EdgeS001G012082F00AtanDown)) = q11EdgeS001G012082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_02245170971c1056 : q11EdgeS001G012082F00AtanShifted.lo = N3.frac (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a7b2e21dc44a59ef : q11EdgeS001G012082F00AtanShifted.hi = N3.frac (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanShifted_exact : atanS q11EdgeS001G012082F00AtanReduced = q11EdgeS001G012082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082F00AtanReduced q11EdgeS001G012082F00AtanRatio q11EdgeS001G012082F00AtanIndex q11EdgeS001G012082F00AtanSeries q11EdgeS001G012082F00AtanShifted
    q11EdgeS001G012082F00AtanIndex_exact q11EdgeS001G012082F00AtanRatio_exact q11EdgeS001G012082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F00AtanSeries.lo = N3.frac (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_58d3d047dc0b479e
  have hBridge5 : q11EdgeS001G012082F00AtanSeries.hi = N3.frac (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f146fa184282d041
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082F00AtanSeries.lo) = N3.frac (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082F00AtanSeries.hi) = N3.frac (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082F00AtanShifted.lo = N3.frac (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02245170971c1056
  have hBridge17 : q11EdgeS001G012082F00AtanShifted.hi = N3.frac (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7b2e21dc44a59ef
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082F00AtanSeries.lo) = q11EdgeS001G012082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082F00AtanSeries.hi) = q11EdgeS001G012082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2232705a1a150f9d : q11EdgeS001G012082F00AtanPositive.lo = N3.frac (61560204690154256893241889873289408386250900900812291249364592075983826059437607351585218520260300365082880161386496481090766685465800323087701640043609258241994004264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2e2d80d2e0d9fd27 : q11EdgeS001G012082F00AtanPositive.hi = N3.frac (61560204690190635171796890503033786107152469988613768698066047767929605500525107404924889996724430675209907523372578768456896043441205558264767555707245090857434791381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F00AtanPositive_exact : atanP q11EdgeS001G012082F00AtanMagnitude = q11EdgeS001G012082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082F00AtanMagnitude q11EdgeS001G012082F00AtanReduced q11EdgeS001G012082F00AtanShifted q11EdgeS001G012082F00AtanPositive
    q11EdgeS001G012082F00AtanReduced_exact q11EdgeS001G012082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F00AtanMagnitude = N3.frac (692135188141285706201) (21966973850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21966973850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21966973849999999999 rfl
  have hInt7 : (1 : Int) * 21966973850000000000 < (692135188141285706201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 670168214291285706200 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082F00AtanShifted.lo = N3.frac (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_02245170971c1056
  have hBridge24 : q11EdgeS001G012082F00AtanShifted.hi = N3.frac (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a7b2e21dc44a59ef
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (66534275055222281791755142396585379473336989277366543889353828093431397779004028945099518917849631986136730069949871163865455577545879367687600269217966533 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61560204690154256893241889873289408386250900900812291249364592075983826059437607351585218520260300365082880161386496481090766685465800323087701640043609258241994004264719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082F00AtanShifted.hi) = N3.frac (61560204690154256893241889873289408386250900900812291249364592075983826059437607351585218520260300365082880161386496481090766685465800323087701640043609258241994004264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (66534275053315012311536050175056270457759053123718608631255295713429661751788585058850086789250490316750928673592296332189852920722353793092971506240116283 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61560204690190635171796890503033786107152469988613768698066047767929605500525107404924889996724430675209907523372578768456896043441205558264767555707245090857434791381233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082F00AtanShifted.lo) = N3.frac (61560204690190635171796890503033786107152469988613768698066047767929605500525107404924889996724430675209907523372578768456896043441205558264767555707245090857434791381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082F00AtanPositive.lo = N3.frac (61560204690154256893241889873289408386250900900812291249364592075983826059437607351585218520260300365082880161386496481090766685465800323087701640043609258241994004264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2232705a1a150f9d
  have hBridge46 : q11EdgeS001G012082F00AtanPositive.hi = N3.frac (61560204690190635171796890503033786107152469988613768698066047767929605500525107404924889996724430675209907523372578768456896043441205558264767555707245090857434791381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e2d80d2e0d9fd27
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61560204690154256893241889873289408386250900900812291249364592075983826059437607351585218520260300365082880161386496481090766685465800323087701640043609258241994004264719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61560204690154256893241889873289408386250900900812291249364592075983826059437607351585218520260300365082880161386496481090766685465800323087701640043609258241994004264719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082F00AtanShifted.hi) = q11EdgeS001G012082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61560204690190635171796890503033786107152469988613768698066047767929605500525107404924889996724430675209907523372578768456896043441205558264767555707245090857434791381233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61560204690190635171796890503033786107152469988613768698066047767929605500525107404924889996724430675209907523372578768456896043441205558264767555707245090857434791381233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082F00AtanShifted.lo) = q11EdgeS001G012082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082F00AtanValue_exact : atanI q11EdgeS001G012082F00AtanArgument = q11EdgeS001G012082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082F00AtanArgument q11EdgeS001G012082F00AtanMagnitude q11EdgeS001G012082F00AtanPositive q11EdgeS001G012082F00AtanValue
    q11EdgeS001G012082F00AtanMagnitude_exact q11EdgeS001G012082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F00AtanArgument = N3.frac (692135188141285706201) (21966973850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21966973850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21966973849999999999 rfl
  have hInt7 : (0 : Int) * 21966973850000000000 ≤ (692135188141285706201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 692135188141285706201 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082F00AtanPositive.lo = N3.frac (61560204690154256893241889873289408386250900900812291249364592075983826059437607351585218520260300365082880161386496481090766685465800323087701640043609258241994004264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2232705a1a150f9d
  have hBridge10 : q11EdgeS001G012082F00AtanPositive.hi = N3.frac (61560204690190635171796890503033786107152469988613768698066047767929605500525107404924889996724430675209907523372578768456896043441205558264767555707245090857434791381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2e2d80d2e0d9fd27
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1692224256316 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61560204690154256893241889873289408386250900900812291249364592075983826059437607351585218520260300365082880161386496481090766685465800323087701640043609258241994004264719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32919544591634973386883358568194690459061366203140005675577727830150768862395836953976646747591538075661041032382856422678956575026106803226460050273971749133473697234944 rfl
  have hInt13 : (61560204690154256893241889873289408386250900900812291249364592075983826059437607351585218520260300365082880161386496481090766685465800323087701640043609258241994004264719 : Int) * 1099511627776 < ((1692224256316 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7078795233853771875362770417699190783234272079197736686150478462137194152754055983500811289740371852415589470689502355155839247757478138745974716778828250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS001G012082F00AtanPositive.lo) = N3.frac (1692224256316) 1099511627776 := root129_rdn_cert (1692224256316 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1692224256318 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61560204690190635171796890503033786107152469988613768698066047767929605500525107404924889996724430675209907523372578768456896043441205558264767555707245090857434791381233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32919545035843723679583060274974055217891662680295348625893887541055485141234954140652378874207180256992930568324787720963778655010362376226194892705543023354471207927807 rfl
  have hInt17 : (61560204690190635171796890503033786107152469988613768698066047767929605500525107404924889996724430675209907523372578768456896043441205558264767555707245090857434791381233 : Int) * 1099511627776 ≤ (1692224256318 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7078794789645021582663068710919826024403975602042393735834318751232477873914938796825079163124729671083699934747571056871017167773222565746239874347256976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS001G012082F00AtanPositive.hi) = N3.frac (1692224256318) 1099511627776 := root129_rup_cert (1692224256318 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082F00AtanValue.lo = N3.frac (423056064079) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G012082F00AtanValue.hi = N3.frac (846112128159) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692224256316 : Int) * 274877906944 = (423056064079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082F00AtanPositive.lo) = q11EdgeS001G012082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692224256318 : Int) * 549755813888 = (846112128159 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082F00AtanPositive.hi) = q11EdgeS001G012082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082F00 : EV := ⟨⟨((366458773829 : Rat) / 1099511627776), ((366458773833 : Rat) / 1099511627776)⟩, ⟨((2344141348615 : Rat) / 2199023255552), ((2344141348617 : Rat) / 2199023255552)⟩, ⟨((423056064079 : Rat) / 274877906944), ((846112128159 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G012082F00AtU_exact : edge q11EdgeS001G012082F00U q11EdgeS001G012082Y = q11EdgeS001G012082F00 := by
  refine q11Edge082_exact q11EdgeS001G012082F00U q11EdgeS001G012082Y q11EdgeS001G012082F00LogArgument q11EdgeS001G012082F00AtanArgument q11EdgeS001G012082F00LogValue q11EdgeS001G012082F00AtanValue q11EdgeS001G012082F00
    q11EdgeS001G012082F00LogArgument_exact q11EdgeS001G012082F00AtanArgument_exact q11EdgeS001G012082F00LogValue_exact q11EdgeS001G012082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F00U = N3.frac (14534838950966999830221) (5008115926149227645000) := rfl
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
  have hInt18 : (0 : Int) * 5008115926149227645000 ≤ (14534838950966999830221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14534838950966999830221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082F00LogValue.lo = N3.frac (2344141348615) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G012082F00LogValue.hi = N3.frac (2344141348617) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2344141348615 : Int) * (2199023255552 : Int) = (2344141348615 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.lo) = N3.frac (2344141348615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2344141348617 : Int) * (2199023255552 : Int) = (2344141348617 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.hi) = N3.frac (2344141348617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082F00AtanValue.lo = N3.frac (423056064079) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G012082F00AtanValue.hi = N3.frac (846112128159) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2344141348615 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (145118093063 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.lo) - (1 : Rat)) = N3.frac (145118093063) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14534838950966999830221 : Int) * (145118093063 : Int) * (11012963388102494182878258135040000 : Int) = (2109268111542146375203916277856923 : Int) * 5008115926149227645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.lo) - (1 : Rat))) = N3.frac (2109268111542146375203916277856923) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (423056064079 : Int) * (2150969411738768395093409792 : Int) = (304935142860708850026796875 : Int) * 1001623185229845529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082F00AtanValue.lo) = N3.frac (304935142860708850026796875) (2150969411738768395093409792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2109268111542146375203916277856923 : Int) * 2150969411738768395093409792 + (304935142860708850026796875 : Int) * 11012963388102494182878258135040000) * (11012963388102494182878258135040000 : Int) = (3670536042988975687341116277856923 : Int) * 11012963388102494182878258135040000 * 2150969411738768395093409792 := rfl
  have hBridge57 : ((q11EdgeS001G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F00AtanValue.lo)) = N3.frac (3670536042988975687341116277856923) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2344141348617 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (145118093065 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.hi) - (1 : Rat)) = N3.frac (145118093065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2202592677620498836575651627008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14534838950966999830221 : Int) * (145118093065 : Int) * (2202592677620498836575651627008000 : Int) = (421853622314243210621170055503473 : Int) * 5008115926149227645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.hi) - (1 : Rat))) = N3.frac (421853622314243210621170055503473) (2202592677620498836575651627008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (846112128159 : Int) * (4301938823477536790186819584 : Int) = (609870285722138491383046875 : Int) * 1001623185229845529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082F00AtanValue.hi) = N3.frac (609870285722138491383046875) (4301938823477536790186819584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2202592677620498836575651627008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2202592677620498836575651627008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((421853622314243210621170055503473 : Int) * 4301938823477536790186819584 + (609870285722138491383046875 : Int) * 2202592677620498836575651627008000) * (2202592677620498836575651627008000 : Int) = (734107208603978118209290055503473 : Int) * 2202592677620498836575651627008000 * 4301938823477536790186819584 := rfl
  have hBridge77 : ((q11EdgeS001G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F00AtanValue.hi)) = N3.frac (734107208603978118209290055503473) (2202592677620498836575651627008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11012963388102494182878258135040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (366458773829 : Int) * 11012963388102494182878258135040000 ≤ (3670536042988975687341116277856923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9577105177147433889253012692533248 rfl
  have hInt80 : (3670536042988975687341116277856923 : Int) * 1099511627776 < ((366458773829 : Int)+1) * 11012963388102494182878258135040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1435858210955060293625245442506751 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F00AtanValue.lo))) = N3.frac (366458773829) 1099511627776 := root129_rdn_cert (366458773829 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2202592677620498836575651627008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((366458773833 : Int)-1) * 2202592677620498836575651627008000 < (734107208603978118209290055503473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2105902221686006232205490596610047 rfl
  have hInt84 : (734107208603978118209290055503473 : Int) * 1099511627776 ≤ (366458773833 : Int) * 2202592677620498836575651627008000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96690455934492604370161030397952 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F00AtanValue.hi))) = N3.frac (366458773833) 1099511627776 := root129_rup_cert (366458773833 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082F00.g.lo = N3.frac (366458773829) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (366458773829 : Int) * 1099511627776 = (366458773829 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F00AtanValue.lo))) = q11EdgeS001G012082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082F00.g.hi = N3.frac (366458773833) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (366458773833 : Int) * 1099511627776 = (366458773833 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F00AtanValue.hi))) = q11EdgeS001G012082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082F00.l.lo = N3.frac (2344141348615) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2344141348615 : Int) * 2199023255552 = (2344141348615 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.lo) = q11EdgeS001G012082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082F00.l.hi = N3.frac (2344141348617) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2344141348617 : Int) * 2199023255552 = (2344141348617 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F00LogValue.hi) = q11EdgeS001G012082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082F00.a.lo = N3.frac (423056064079) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (423056064079 : Int) * 274877906944 = (423056064079 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G012082F00AtanValue.lo = q11EdgeS001G012082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082F00.a.hi = N3.frac (846112128159) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (846112128159 : Int) * 549755813888 = (846112128159 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G012082F00AtanValue.hi = q11EdgeS001G012082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082F00_exact : edge (q11EdgeS001G012082X + frequencyEdge 0) q11EdgeS001G012082Y = q11EdgeS001G012082F00 := by
  rw [q11EdgeS001G012082F00U_exact]
  exact q11EdgeS001G012082F00AtU_exact

end Li2Lean.P0.Q11Data
end
