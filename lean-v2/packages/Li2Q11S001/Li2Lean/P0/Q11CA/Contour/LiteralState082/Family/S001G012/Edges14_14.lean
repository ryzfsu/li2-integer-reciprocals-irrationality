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
def q11EdgeS001G012082E0U : Rat := ((12030780987892386007721 : Rat) / 5008115926149227645000)
def q11EdgeS001G012082E0LogArgument : Rat := ((144952494820228718865028136788030224671613841 : Rat) / 25081225129749536167070217430032246025000000)
def q11EdgeS001G012082E0AtanArgument : Rat := ((12030780987892386007721 : Rat) / 461306450850000000000)
theorem q11EdgeS001G012082E0U_exact : q11EdgeS001G012082X = q11EdgeS001G012082E0U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : q11EdgeS001G012082E0U = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030780987892386007721 : Int) * 5008115926149227645000 = (12030780987892386007721 : Int) * 5008115926149227645000 := rfl
  have hBridge6 : q11EdgeS001G012082X = q11EdgeS001G012082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G012082E0LogArgument_exact : q11EdgeS001G012082E0U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082E0LogArgument := by
  have hBridge1 : q11EdgeS001G012082E0U = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hInt2 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030780987892386007721 : Int) * (12030780987892386007721 : Int) * (25081225129749536167070217430032246025000000 : Int) = (144739691178632895399305636788030224671613841 : Int) * 5008115926149227645000 * 5008115926149227645000 := rfl
  have hBridge6 : (q11EdgeS001G012082E0U * q11EdgeS001G012082E0U) = N3.frac (144739691178632895399305636788030224671613841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0U ^ 2) = (q11EdgeS001G012082E0U * q11EdgeS001G012082E0U) := pow_two q11EdgeS001G012082E0U
  have hBridge8 : (q11EdgeS001G012082E0U ^ 2) = N3.frac (144739691178632895399305636788030224671613841) (25081225129749536167070217430032246025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144739691178632895399305636788030224671613841 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 25081225129749536167070217430032246025000000) * (25081225129749536167070217430032246025000000 : Int) = (144952494820228718865028136788030224671613841 : Int) * 25081225129749536167070217430032246025000000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082E0U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (144952494820228718865028136788030224671613841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082E0LogArgument = N3.frac (144952494820228718865028136788030224671613841) (25081225129749536167070217430032246025000000) := rfl
  have hInt23 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144952494820228718865028136788030224671613841 : Int) * 25081225129749536167070217430032246025000000 = (144952494820228718865028136788030224671613841 : Int) * 25081225129749536167070217430032246025000000 := rfl
  have hBridge26 : ((q11EdgeS001G012082E0U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082E0AtanArgument_exact : q11EdgeS001G012082E0U / q11EdgeS001G012082Y = q11EdgeS001G012082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G012082E0U = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12030780987892386007721 : Int) * 1001623185229845529 * (461306450850000000000 : Int) = (12030780987892386007721 : Int) * 5008115926149227645000 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082E0U / q11EdgeS001G012082Y) = N3.frac (12030780987892386007721) (461306450850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082E0AtanArgument = N3.frac (12030780987892386007721) (461306450850000000000) := rfl
  have hInt10 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12030780987892386007721 : Int) * 461306450850000000000 = (12030780987892386007721 : Int) * 461306450850000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082E0U / q11EdgeS001G012082Y) = q11EdgeS001G012082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082E0LogK : Int := 3
def q11EdgeS001G012082E0LogDown : Rat := ((794304069605 : Rat) / 1099511627776)
def q11EdgeS001G012082E0LogUp : Rat := ((397152034803 : Rat) / 549755813888)
def q11EdgeS001G012082E0LogY : Rat := ((-305207558171 : Rat) / 1893815697381)
theorem q11EdgeS001G012082E0LogK_exact : logRed q11EdgeS001G012082E0LogArgument = q11EdgeS001G012082E0LogK := by
  have hBridge1 : q11EdgeS001G012082E0LogArgument = N3.frac (144952494820228718865028136788030224671613841) (25081225129749536167070217430032246025000000) := rfl
  have hInt2 : (25081225129749536167070217430032246025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (500740298781357367421365726223775824787761 : Int) * 144952494820228718865028136788030224671613841 + (-2893939797194799635387624364455339399722927 : Int) * 25081225129749536167070217430032246025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082E0LogArgument.num = (144952494820228718865028136788030224671613841 : Int) ∧ q11EdgeS001G012082E0LogArgument.den = (25081225129749536167070217430032246025000000 : Nat) := N3.canonical hInt2 (500740298781357367421365726223775824787761) (-2893939797194799635387624364455339399722927) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144952494820228718865028136788030224671613841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144952494820228718865028136788030224671613841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144952494820228718865028136788030224671613841 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (144952494820228718865028136788030224671613841 : Int) * 1 * (100324900518998144668280869720128984100000000 : Int) = (144952494820228718865028136788030224671613841 : Int) * 25081225129749536167070217430032246025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082E0LogArgument / pow2z (2 : Int)) = N3.frac (144952494820228718865028136788030224671613841) (100324900518998144668280869720128984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100324900518998144668280869720128984100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100324900518998144668280869720128984099999999 rfl
  have hInt41 : (4 : Int) * 100324900518998144668280869720128984100000000 < (144952494820228718865028136788030224671613841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33557882384693577921960931483574737614841522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G012082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G012082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144952494820228718865028136788030224671613841 : Int) - (Nat.log2 25081225129749536167070217430032246025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G012082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G012082E0LogDown_exact : rdn (q11EdgeS001G012082E0LogArgument / pow2z q11EdgeS001G012082E0LogK) = q11EdgeS001G012082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G012082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G012082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E0LogArgument = N3.frac (144952494820228718865028136788030224671613841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200649801037996289336561739440257968200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144952494820228718865028136788030224671613841 : Int) * 1 * (200649801037996289336561739440257968200000000 : Int) = (144952494820228718865028136788030224671613841 : Int) * 25081225129749536167070217430032246025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E0LogArgument / pow2z q11EdgeS001G012082E0LogK) = N3.frac (144952494820228718865028136788030224671613841) (200649801037996289336561739440257968200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200649801037996289336561739440257968200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (794304069605 : Int) * 200649801037996289336561739440257968200000000 ≤ (144952494820228718865028136788030224671613841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67881316990110764112961689084452817801647616 rfl
  have hInt18 : (144952494820228718865028136788030224671613841 : Int) * 1099511627776 < ((794304069605 : Int)+1) * 200649801037996289336561739440257968200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132768484047885525223600050355805150398352383 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082E0LogArgument / pow2z q11EdgeS001G012082E0LogK)) = N3.frac (794304069605) 1099511627776 := root129_rdn_cert (794304069605 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082E0LogDown = N3.frac (794304069605) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794304069605 : Int) * 1099511627776 = (794304069605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082E0LogArgument / pow2z q11EdgeS001G012082E0LogK)) = q11EdgeS001G012082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082E0LogUp_exact : rup (q11EdgeS001G012082E0LogArgument / pow2z q11EdgeS001G012082E0LogK) = q11EdgeS001G012082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G012082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G012082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E0LogArgument = N3.frac (144952494820228718865028136788030224671613841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200649801037996289336561739440257968200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144952494820228718865028136788030224671613841 : Int) * 1 * (200649801037996289336561739440257968200000000 : Int) = (144952494820228718865028136788030224671613841 : Int) * 25081225129749536167070217430032246025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E0LogArgument / pow2z q11EdgeS001G012082E0LogK) = N3.frac (144952494820228718865028136788030224671613841) (200649801037996289336561739440257968200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200649801037996289336561739440257968200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((794304069606 : Int)-1) * 200649801037996289336561739440257968200000000 < (144952494820228718865028136788030224671613841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67881316990110764112961689084452817801647615 rfl
  have hInt18 : (144952494820228718865028136788030224671613841 : Int) * 1099511627776 ≤ (794304069606 : Int) * 200649801037996289336561739440257968200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132768484047885525223600050355805150398352384 rfl
  have hBridge19 : (rup (q11EdgeS001G012082E0LogArgument / pow2z q11EdgeS001G012082E0LogK)) = N3.frac (794304069606) 1099511627776 := root129_rup_cert (794304069606 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082E0LogUp = N3.frac (397152034803) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (794304069606 : Int) * 549755813888 = (397152034803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082E0LogArgument / pow2z q11EdgeS001G012082E0LogK)) = q11EdgeS001G012082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082E0LogY_exact : logCoordinate q11EdgeS001G012082E0LogDown = q11EdgeS001G012082E0LogY := by
  have hBridge1 : q11EdgeS001G012082E0LogDown = N3.frac (794304069605) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((794304069605 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-305207558171 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082E0LogDown - (1 : Rat)) = N3.frac (-305207558171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((794304069605 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1893815697381 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082E0LogDown + (1 : Rat)) = N3.frac (1893815697381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-305207558171 : Int) * 1099511627776 * (1893815697381 : Int) = (-305207558171 : Int) * 1099511627776 * (1893815697381 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082E0LogDown - (1 : Rat)) / (q11EdgeS001G012082E0LogDown + (1 : Rat))) = N3.frac (-305207558171) (1893815697381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082E0LogDown = ((q11EdgeS001G012082E0LogDown - (1 : Rat)) / (q11EdgeS001G012082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082E0LogDown = N3.frac (-305207558171) (1893815697381) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt23 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-305207558171 : Int) * 1893815697381 = (-305207558171 : Int) * 1893815697381 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082E0LogDown = q11EdgeS001G012082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082E0LogH0 : Rat := ((25609332559112449073513904880769631052929354890770759607938495833122690701553420316561448636549265720867818816979654607484748 : Rat) / 25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265)
def q11EdgeS001G012082E0LogH1 : Rat := ((2396847929570743613923056236981568282328666577552163082614848205256270434712022438572579361441033363 : Rat) / 7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865)
def q11EdgeS001G012082E0LogH2 : Rat := ((402180292806261370391444934040775413968286309553138544363355826517550472288 : Rat) / 1973533451127207156120744888763629040668799974286155089226937188446938806465)
def q11EdgeS001G012082E0LogH3 : Rat := ((16046097508357546679005007620573743374206832405839 : Rat) / 110052284880227774292924897174001017563163048960213)
def q11EdgeS001G012082E0LogH4 : Rat := ((497410885607356249538740 : Rat) / 4383546316901501896983419)
def q11EdgeS001G012082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082E0LogP1 : Rat := ((93151653564704348865241 : Rat) / 3586537895646683370259161)
def q11EdgeS001G012082E0LogP2 : Rat := ((8677230561838696425062748414061814284377988081 : Rat) / 12863254076909739852419793176181937117772304423921)
def q11EdgeS001G012082E0LogP3 : Rat := ((808298375197463125736476037933852180537350034247464491062370973192521 : Rat) / 46134548208168478974251179217851068483166752645650378709201129080577790281)
def q11EdgeS001G012082E0LogP4 : Rat := ((75294330223307499223615265455715948469122110206404663679072969312940469849317972997378062561 : Rat) / 165463305447135043506304712672279364563637530949789154793662616152120587296457519274721947677014241)
def q11EdgeS001G012082E0LogP5 : Rat := ((7013791364347988401973275942560707516118637476201087954478283383268639043693461137685820452554280135237107456342201 : Rat) / 593440415325112120738609805898955369881934904493986436300257696244315273350150663440335242082573167890654150589794857711801)
def q11EdgeS001G012082E0LogP6 : Rat := ((653346263346858872349420205402361495455564263141523301958547748523924510909080443105694768241222742559546779063841846840604173222930335441 : Rat) / 2128396538371821413983279221818360435711822404872313492179649250990142903891320187517073028831177570117613283585801619831113121713634784568818058961)
theorem q11EdgeS001G012082E0LogH6_exact : hsum (q11EdgeS001G012082E0LogY ^ 2) 6 0 = q11EdgeS001G012082E0LogH6 := by
  have hBridge1 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt2 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge6 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge8 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082E0LogH5_exact : hsum (q11EdgeS001G012082E0LogY ^ 2) 5 1 = q11EdgeS001G012082E0LogH5 := by
  have hBridge1 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt2 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge6 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge8 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93151653564704348865241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3586537895646683370259161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH6)) = q11EdgeS001G012082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082E0LogY ^ 2) 5 0 q11EdgeS001G012082E0LogH6 q11EdgeS001G012082E0LogH5 q11EdgeS001G012082E0LogH6_exact hBridge32
theorem q11EdgeS001G012082E0LogH4_exact : hsum (q11EdgeS001G012082E0LogY ^ 2) 4 2 = q11EdgeS001G012082E0LogH4 := by
  have hBridge1 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt2 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge6 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge8 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E0LogH4 = N3.frac (497410885607356249538740) (4383546316901501896983419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39451916852113517072850771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93151653564704348865241 : Int) * (1 : Int) * (39451916852113517072850771 : Int) = (93151653564704348865241 : Int) * 3586537895646683370259161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH5) = N3.frac (93151653564704348865241) (39451916852113517072850771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39451916852113517072850771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4383546316901501896983419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39451916852113517072850771 + (93151653564704348865241 : Int) * 9) * (4383546316901501896983419 : Int) = (497410885607356249538740 : Int) * 9 * 39451916852113517072850771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH5)) = N3.frac (497410885607356249538740) (4383546316901501896983419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4383546316901501896983419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4383546316901501896983419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (497410885607356249538740 : Int) * 4383546316901501896983419 = (497410885607356249538740 : Int) * 4383546316901501896983419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH5)) = q11EdgeS001G012082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082E0LogY ^ 2) 4 1 q11EdgeS001G012082E0LogH5 q11EdgeS001G012082E0LogH4 q11EdgeS001G012082E0LogH5_exact hBridge32
theorem q11EdgeS001G012082E0LogH3_exact : hsum (q11EdgeS001G012082E0LogY ^ 2) 3 3 = q11EdgeS001G012082E0LogH3 := by
  have hBridge1 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt2 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge6 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge8 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E0LogH3 = N3.frac (16046097508357546679005007620573743374206832405839) (110052284880227774292924897174001017563163048960213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082E0LogH4 = N3.frac (497410885607356249538740) (4383546316901501896983419) := rfl
  have hInt19 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4383546316901501896983419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15721754982889682041846413882000145366166149851459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93151653564704348865241 : Int) * (497410885607356249538740 : Int) * (15721754982889682041846413882000145366166149851459 : Int) = (46334646495409233879799105510514001148668936340 : Int) * 3586537895646683370259161 * 4383546316901501896983419 := rfl
  have hBridge23 : ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH4) = N3.frac (46334646495409233879799105510514001148668936340) (15721754982889682041846413882000145366166149851459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15721754982889682041846413882000145366166149851459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110052284880227774292924897174001017563163048960213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15721754982889682041846413882000145366166149851459 + (46334646495409233879799105510514001148668936340 : Int) * 7) * (110052284880227774292924897174001017563163048960213 : Int) = (16046097508357546679005007620573743374206832405839 : Int) * 7 * 15721754982889682041846413882000145366166149851459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH4)) = N3.frac (16046097508357546679005007620573743374206832405839) (110052284880227774292924897174001017563163048960213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110052284880227774292924897174001017563163048960213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110052284880227774292924897174001017563163048960213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16046097508357546679005007620573743374206832405839 : Int) * 110052284880227774292924897174001017563163048960213 = (16046097508357546679005007620573743374206832405839 : Int) * 110052284880227774292924897174001017563163048960213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH4)) = q11EdgeS001G012082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082E0LogY ^ 2) 3 2 q11EdgeS001G012082E0LogH4 q11EdgeS001G012082E0LogH3 q11EdgeS001G012082E0LogH4_exact hBridge32
theorem q11EdgeS001G012082E0LogH2_exact : hsum (q11EdgeS001G012082E0LogY ^ 2) 2 4 = q11EdgeS001G012082E0LogH2 := by
  have hBridge1 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt2 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge6 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge8 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E0LogH2 = N3.frac (402180292806261370391444934040775413968286309553138544363355826517550472288) (1973533451127207156120744888763629040668799974286155089226937188446938806465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082E0LogH3 = N3.frac (16046097508357546679005007620573743374206832405839) (110052284880227774292924897174001017563163048960213) := rfl
  have hInt19 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (110052284880227774292924897174001017563163048960213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (394706690225441431224148977752725808133759994857231017845387437689387761293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93151653564704348865241 : Int) * (16046097508357546679005007620573743374206832405839 : Int) * (394706690225441431224148977752725808133759994857231017845387437689387761293 : Int) = (1494720516163987833459191257609921166905262939181505303593677765632542199 : Int) * 3586537895646683370259161 * 110052284880227774292924897174001017563163048960213 := rfl
  have hBridge23 : ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH3) = N3.frac (1494720516163987833459191257609921166905262939181505303593677765632542199) (394706690225441431224148977752725808133759994857231017845387437689387761293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (394706690225441431224148977752725808133759994857231017845387437689387761293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1973533451127207156120744888763629040668799974286155089226937188446938806465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 394706690225441431224148977752725808133759994857231017845387437689387761293 + (1494720516163987833459191257609921166905262939181505303593677765632542199 : Int) * 5) * (1973533451127207156120744888763629040668799974286155089226937188446938806465 : Int) = (402180292806261370391444934040775413968286309553138544363355826517550472288 : Int) * 5 * 394706690225441431224148977752725808133759994857231017845387437689387761293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH3)) = N3.frac (402180292806261370391444934040775413968286309553138544363355826517550472288) (1973533451127207156120744888763629040668799974286155089226937188446938806465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1973533451127207156120744888763629040668799974286155089226937188446938806465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1973533451127207156120744888763629040668799974286155089226937188446938806465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402180292806261370391444934040775413968286309553138544363355826517550472288 : Int) * 1973533451127207156120744888763629040668799974286155089226937188446938806465 = (402180292806261370391444934040775413968286309553138544363355826517550472288 : Int) * 1973533451127207156120744888763629040668799974286155089226937188446938806465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH3)) = q11EdgeS001G012082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082E0LogY ^ 2) 2 3 q11EdgeS001G012082E0LogH3 q11EdgeS001G012082E0LogH2 q11EdgeS001G012082E0LogH3_exact hBridge32
theorem q11EdgeS001G012082E0LogH1_exact : hsum (q11EdgeS001G012082E0LogY ^ 2) 1 5 = q11EdgeS001G012082E0LogH1 := by
  have hBridge1 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt2 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge6 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge8 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E0LogH1 = N3.frac (2396847929570743613923056236981568282328666577552163082614848205256270434712022438572579361441033363) (7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082E0LogH2 = N3.frac (402180292806261370391444934040775413968286309553138544363355826517550472288) (1973533451127207156120744888763629040668799974286155089226937188446938806465) := rfl
  have hInt19 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1973533451127207156120744888763629040668799974286155089226937188446938806465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93151653564704348865241 : Int) * (402180292806261370391444934040775413968286309553138544363355826517550472288 : Int) * (7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865 : Int) = (37463759306040215777600148876844009847168451045910319816325715679736134373646700766358996416941408 : Int) * 3586537895646683370259161 * 1973533451127207156120744888763629040668799974286155089226937188446938806465 := rfl
  have hBridge23 : ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH2) = N3.frac (37463759306040215777600148876844009847168451045910319816325715679736134373646700766358996416941408) (7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865 + (37463759306040215777600148876844009847168451045910319816325715679736134373646700766358996416941408 : Int) * 3) * (7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865 : Int) = (2396847929570743613923056236981568282328666577552163082614848205256270434712022438572579361441033363 : Int) * 3 * 7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH2)) = N3.frac (2396847929570743613923056236981568282328666577552163082614848205256270434712022438572579361441033363) (7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2396847929570743613923056236981568282328666577552163082614848205256270434712022438572579361441033363 : Int) * 7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865 = (2396847929570743613923056236981568282328666577552163082614848205256270434712022438572579361441033363 : Int) * 7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH2)) = q11EdgeS001G012082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082E0LogY ^ 2) 1 4 q11EdgeS001G012082E0LogH2 q11EdgeS001G012082E0LogH1 q11EdgeS001G012082E0LogH2_exact hBridge32
theorem q11EdgeS001G012082E0LogH0_exact : hsum (q11EdgeS001G012082E0LogY ^ 2) 0 6 = q11EdgeS001G012082E0LogH0 := by
  have hBridge1 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt2 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge6 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge8 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082E0LogH0 = N3.frac (25609332559112449073513904880769631052929354890770759607938495833122690701553420316561448636549265720867818816979654607484748) (25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082E0LogH1 = N3.frac (2396847929570743613923056236981568282328666577552163082614848205256270434712022438572579361441033363) (7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865) := rfl
  have hInt19 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93151653564704348865241 : Int) * (2396847929570743613923056236981568282328666577552163082614848205256270434712022438572579361441033363 : Int) * (25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265 : Int) = (223270347982652797473374295092095785757695087416895388427472160449204008241419713835996614128080205545391263971763472035483 : Int) * 3586537895646683370259161 * 7078152510794110194436368264314172817444494379518758288395567468729602901015127213418661095072275865 := rfl
  have hBridge23 : ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH1) = N3.frac (223270347982652797473374295092095785757695087416895388427472160449204008241419713835996614128080205545391263971763472035483) (25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265 + (223270347982652797473374295092095785757695087416895388427472160449204008241419713835996614128080205545391263971763472035483 : Int) * 1) * (25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265 : Int) = (25609332559112449073513904880769631052929354890770759607938495833122690701553420316561448636549265720867818816979654607484748 : Int) * 1 * 25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH1)) = N3.frac (25609332559112449073513904880769631052929354890770759607938495833122690701553420316561448636549265720867818816979654607484748) (25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25609332559112449073513904880769631052929354890770759607938495833122690701553420316561448636549265720867818816979654607484748 : Int) * 25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265 = (25609332559112449073513904880769631052929354890770759607938495833122690701553420316561448636549265720867818816979654607484748 : Int) * 25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082E0LogY ^ 2) * q11EdgeS001G012082E0LogH1)) = q11EdgeS001G012082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082E0LogY ^ 2) 0 5 q11EdgeS001G012082E0LogH1 q11EdgeS001G012082E0LogH0 q11EdgeS001G012082E0LogH1_exact hBridge32
theorem q11EdgeS001G012082E0LogP0_exact : (q11EdgeS001G012082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082E0LogP0 := by
  have hBridge1 : q11EdgeS001G012082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082E0LogP1_exact : (q11EdgeS001G012082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082E0LogP1 := by
  have hBridge1 : q11EdgeS001G012082E0LogP1 = N3.frac (93151653564704348865241) (3586537895646683370259161) := rfl
  have hBridge2 : q11EdgeS001G012082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt4 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge8 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge10 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93151653564704348865241 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1 * 3586537895646683370259161 := rfl
  have hBridge15 : (q11EdgeS001G012082E0LogP0 * (q11EdgeS001G012082E0LogY ^ 2)) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93151653564704348865241 : Int) * 3586537895646683370259161 = (93151653564704348865241 : Int) * 3586537895646683370259161 := rfl
  have hBridge19 : (q11EdgeS001G012082E0LogP0 * (q11EdgeS001G012082E0LogY ^ 2)) = q11EdgeS001G012082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E0LogY ^ 2) 0 q11EdgeS001G012082E0LogP0 q11EdgeS001G012082E0LogP1 q11EdgeS001G012082E0LogP0_exact hBridge19
theorem q11EdgeS001G012082E0LogP2_exact : (q11EdgeS001G012082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082E0LogP2 := by
  have hBridge1 : q11EdgeS001G012082E0LogP2 = N3.frac (8677230561838696425062748414061814284377988081) (12863254076909739852419793176181937117772304423921) := rfl
  have hBridge2 : q11EdgeS001G012082E0LogP1 = N3.frac (93151653564704348865241) (3586537895646683370259161) := rfl
  have hBridge3 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt4 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge8 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge10 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge9.trans hBridge8
  have hInt11 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12863254076909739852419793176181937117772304423921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93151653564704348865241 : Int) * (93151653564704348865241 : Int) * (12863254076909739852419793176181937117772304423921 : Int) = (8677230561838696425062748414061814284377988081 : Int) * 3586537895646683370259161 * 3586537895646683370259161 := rfl
  have hBridge15 : (q11EdgeS001G012082E0LogP1 * (q11EdgeS001G012082E0LogY ^ 2)) = N3.frac (8677230561838696425062748414061814284377988081) (12863254076909739852419793176181937117772304423921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12863254076909739852419793176181937117772304423921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12863254076909739852419793176181937117772304423921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8677230561838696425062748414061814284377988081 : Int) * 12863254076909739852419793176181937117772304423921 = (8677230561838696425062748414061814284377988081 : Int) * 12863254076909739852419793176181937117772304423921 := rfl
  have hBridge19 : (q11EdgeS001G012082E0LogP1 * (q11EdgeS001G012082E0LogY ^ 2)) = q11EdgeS001G012082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E0LogY ^ 2) 1 q11EdgeS001G012082E0LogP1 q11EdgeS001G012082E0LogP2 q11EdgeS001G012082E0LogP1_exact hBridge19
theorem q11EdgeS001G012082E0LogP3_exact : (q11EdgeS001G012082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082E0LogP3 := by
  have hBridge1 : q11EdgeS001G012082E0LogP3 = N3.frac (808298375197463125736476037933852180537350034247464491062370973192521) (46134548208168478974251179217851068483166752645650378709201129080577790281) := rfl
  have hBridge2 : q11EdgeS001G012082E0LogP2 = N3.frac (8677230561838696425062748414061814284377988081) (12863254076909739852419793176181937117772304423921) := rfl
  have hBridge3 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt4 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge8 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge10 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge9.trans hBridge8
  have hInt11 : (12863254076909739852419793176181937117772304423921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46134548208168478974251179217851068483166752645650378709201129080577790281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8677230561838696425062748414061814284377988081 : Int) * (93151653564704348865241 : Int) * (46134548208168478974251179217851068483166752645650378709201129080577790281 : Int) = (808298375197463125736476037933852180537350034247464491062370973192521 : Int) * 12863254076909739852419793176181937117772304423921 * 3586537895646683370259161 := rfl
  have hBridge15 : (q11EdgeS001G012082E0LogP2 * (q11EdgeS001G012082E0LogY ^ 2)) = N3.frac (808298375197463125736476037933852180537350034247464491062370973192521) (46134548208168478974251179217851068483166752645650378709201129080577790281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46134548208168478974251179217851068483166752645650378709201129080577790281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46134548208168478974251179217851068483166752645650378709201129080577790281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (808298375197463125736476037933852180537350034247464491062370973192521 : Int) * 46134548208168478974251179217851068483166752645650378709201129080577790281 = (808298375197463125736476037933852180537350034247464491062370973192521 : Int) * 46134548208168478974251179217851068483166752645650378709201129080577790281 := rfl
  have hBridge19 : (q11EdgeS001G012082E0LogP2 * (q11EdgeS001G012082E0LogY ^ 2)) = q11EdgeS001G012082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E0LogY ^ 2) 2 q11EdgeS001G012082E0LogP2 q11EdgeS001G012082E0LogP3 q11EdgeS001G012082E0LogP2_exact hBridge19
theorem q11EdgeS001G012082E0LogP4_exact : (q11EdgeS001G012082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082E0LogP4 := by
  have hBridge1 : q11EdgeS001G012082E0LogP4 = N3.frac (75294330223307499223615265455715948469122110206404663679072969312940469849317972997378062561) (165463305447135043506304712672279364563637530949789154793662616152120587296457519274721947677014241) := rfl
  have hBridge2 : q11EdgeS001G012082E0LogP3 = N3.frac (808298375197463125736476037933852180537350034247464491062370973192521) (46134548208168478974251179217851068483166752645650378709201129080577790281) := rfl
  have hBridge3 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt4 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge8 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge10 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge9.trans hBridge8
  have hInt11 : (46134548208168478974251179217851068483166752645650378709201129080577790281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (165463305447135043506304712672279364563637530949789154793662616152120587296457519274721947677014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (808298375197463125736476037933852180537350034247464491062370973192521 : Int) * (93151653564704348865241 : Int) * (165463305447135043506304712672279364563637530949789154793662616152120587296457519274721947677014241 : Int) = (75294330223307499223615265455715948469122110206404663679072969312940469849317972997378062561 : Int) * 46134548208168478974251179217851068483166752645650378709201129080577790281 * 3586537895646683370259161 := rfl
  have hBridge15 : (q11EdgeS001G012082E0LogP3 * (q11EdgeS001G012082E0LogY ^ 2)) = N3.frac (75294330223307499223615265455715948469122110206404663679072969312940469849317972997378062561) (165463305447135043506304712672279364563637530949789154793662616152120587296457519274721947677014241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (165463305447135043506304712672279364563637530949789154793662616152120587296457519274721947677014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (165463305447135043506304712672279364563637530949789154793662616152120587296457519274721947677014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75294330223307499223615265455715948469122110206404663679072969312940469849317972997378062561 : Int) * 165463305447135043506304712672279364563637530949789154793662616152120587296457519274721947677014241 = (75294330223307499223615265455715948469122110206404663679072969312940469849317972997378062561 : Int) * 165463305447135043506304712672279364563637530949789154793662616152120587296457519274721947677014241 := rfl
  have hBridge19 : (q11EdgeS001G012082E0LogP3 * (q11EdgeS001G012082E0LogY ^ 2)) = q11EdgeS001G012082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E0LogY ^ 2) 3 q11EdgeS001G012082E0LogP3 q11EdgeS001G012082E0LogP4 q11EdgeS001G012082E0LogP3_exact hBridge19
theorem q11EdgeS001G012082E0LogP5_exact : (q11EdgeS001G012082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082E0LogP5 := by
  have hBridge1 : q11EdgeS001G012082E0LogP5 = N3.frac (7013791364347988401973275942560707516118637476201087954478283383268639043693461137685820452554280135237107456342201) (593440415325112120738609805898955369881934904493986436300257696244315273350150663440335242082573167890654150589794857711801) := rfl
  have hBridge2 : q11EdgeS001G012082E0LogP4 = N3.frac (75294330223307499223615265455715948469122110206404663679072969312940469849317972997378062561) (165463305447135043506304712672279364563637530949789154793662616152120587296457519274721947677014241) := rfl
  have hBridge3 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt4 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge8 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge10 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge9.trans hBridge8
  have hInt11 : (165463305447135043506304712672279364563637530949789154793662616152120587296457519274721947677014241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (593440415325112120738609805898955369881934904493986436300257696244315273350150663440335242082573167890654150589794857711801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75294330223307499223615265455715948469122110206404663679072969312940469849317972997378062561 : Int) * (93151653564704348865241 : Int) * (593440415325112120738609805898955369881934904493986436300257696244315273350150663440335242082573167890654150589794857711801 : Int) = (7013791364347988401973275942560707516118637476201087954478283383268639043693461137685820452554280135237107456342201 : Int) * 165463305447135043506304712672279364563637530949789154793662616152120587296457519274721947677014241 * 3586537895646683370259161 := rfl
  have hBridge15 : (q11EdgeS001G012082E0LogP4 * (q11EdgeS001G012082E0LogY ^ 2)) = N3.frac (7013791364347988401973275942560707516118637476201087954478283383268639043693461137685820452554280135237107456342201) (593440415325112120738609805898955369881934904493986436300257696244315273350150663440335242082573167890654150589794857711801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (593440415325112120738609805898955369881934904493986436300257696244315273350150663440335242082573167890654150589794857711801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593440415325112120738609805898955369881934904493986436300257696244315273350150663440335242082573167890654150589794857711801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7013791364347988401973275942560707516118637476201087954478283383268639043693461137685820452554280135237107456342201 : Int) * 593440415325112120738609805898955369881934904493986436300257696244315273350150663440335242082573167890654150589794857711801 = (7013791364347988401973275942560707516118637476201087954478283383268639043693461137685820452554280135237107456342201 : Int) * 593440415325112120738609805898955369881934904493986436300257696244315273350150663440335242082573167890654150589794857711801 := rfl
  have hBridge19 : (q11EdgeS001G012082E0LogP4 * (q11EdgeS001G012082E0LogY ^ 2)) = q11EdgeS001G012082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E0LogY ^ 2) 4 q11EdgeS001G012082E0LogP4 q11EdgeS001G012082E0LogP5 q11EdgeS001G012082E0LogP4_exact hBridge19
theorem q11EdgeS001G012082E0LogP6_exact : (q11EdgeS001G012082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082E0LogP6 := by
  have hBridge1 : q11EdgeS001G012082E0LogP6 = N3.frac (653346263346858872349420205402361495455564263141523301958547748523924510909080443105694768241222742559546779063841846840604173222930335441) (2128396538371821413983279221818360435711822404872313492179649250990142903891320187517073028831177570117613283585801619831113121713634784568818058961) := rfl
  have hBridge2 : q11EdgeS001G012082E0LogP5 = N3.frac (7013791364347988401973275942560707516118637476201087954478283383268639043693461137685820452554280135237107456342201) (593440415325112120738609805898955369881934904493986436300257696244315273350150663440335242082573167890654150589794857711801) := rfl
  have hBridge3 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hInt4 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge8 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge10 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge9.trans hBridge8
  have hInt11 : (593440415325112120738609805898955369881934904493986436300257696244315273350150663440335242082573167890654150589794857711801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2128396538371821413983279221818360435711822404872313492179649250990142903891320187517073028831177570117613283585801619831113121713634784568818058961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7013791364347988401973275942560707516118637476201087954478283383268639043693461137685820452554280135237107456342201 : Int) * (93151653564704348865241 : Int) * (2128396538371821413983279221818360435711822404872313492179649250990142903891320187517073028831177570117613283585801619831113121713634784568818058961 : Int) = (653346263346858872349420205402361495455564263141523301958547748523924510909080443105694768241222742559546779063841846840604173222930335441 : Int) * 593440415325112120738609805898955369881934904493986436300257696244315273350150663440335242082573167890654150589794857711801 * 3586537895646683370259161 := rfl
  have hBridge15 : (q11EdgeS001G012082E0LogP5 * (q11EdgeS001G012082E0LogY ^ 2)) = N3.frac (653346263346858872349420205402361495455564263141523301958547748523924510909080443105694768241222742559546779063841846840604173222930335441) (2128396538371821413983279221818360435711822404872313492179649250990142903891320187517073028831177570117613283585801619831113121713634784568818058961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2128396538371821413983279221818360435711822404872313492179649250990142903891320187517073028831177570117613283585801619831113121713634784568818058961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2128396538371821413983279221818360435711822404872313492179649250990142903891320187517073028831177570117613283585801619831113121713634784568818058961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (653346263346858872349420205402361495455564263141523301958547748523924510909080443105694768241222742559546779063841846840604173222930335441 : Int) * 2128396538371821413983279221818360435711822404872313492179649250990142903891320187517073028831177570117613283585801619831113121713634784568818058961 = (653346263346858872349420205402361495455564263141523301958547748523924510909080443105694768241222742559546779063841846840604173222930335441 : Int) * 2128396538371821413983279221818360435711822404872313492179649250990142903891320187517073028831177570117613283585801619831113121713634784568818058961 := rfl
  have hBridge19 : (q11EdgeS001G012082E0LogP5 * (q11EdgeS001G012082E0LogY ^ 2)) = q11EdgeS001G012082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E0LogY ^ 2) 5 q11EdgeS001G012082E0LogP5 q11EdgeS001G012082E0LogP6 q11EdgeS001G012082E0LogP5_exact hBridge19
def q11EdgeS001G012082E0LogPositive : QI := ⟨((1928858408797 : Rat) / 1099511627776), ((1928858409023 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082E0LogPositive_exact : logPos q11EdgeS001G012082E0LogArgument q11EdgeS001G012082E0LogK = q11EdgeS001G012082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082E0LogArgument q11EdgeS001G012082E0LogK q11EdgeS001G012082E0LogDown q11EdgeS001G012082E0LogUp q11EdgeS001G012082E0LogY q11EdgeS001G012082E0LogH0 q11EdgeS001G012082E0LogP6 q11EdgeS001G012082E0LogPositive
    q11EdgeS001G012082E0LogDown_exact q11EdgeS001G012082E0LogUp_exact q11EdgeS001G012082E0LogY_exact q11EdgeS001G012082E0LogH0_exact q11EdgeS001G012082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082E0LogDown = N3.frac (794304069605) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082E0LogUp = N3.frac (397152034803) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G012082E0LogY = N3.frac (-305207558171) (1893815697381) := rfl
  have hBridge7 : q11EdgeS001G012082E0LogH0 = N3.frac (25609332559112449073513904880769631052929354890770759607938495833122690701553420316561448636549265720867818816979654607484748) (25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265) := rfl
  have hBridge8 : q11EdgeS001G012082E0LogP6 = N3.frac (653346263346858872349420205402361495455564263141523301958547748523924510909080443105694768241222742559546779063841846840604173222930335441) (2128396538371821413983279221818360435711822404872313492179649250990142903891320187517073028831177570117613283585801619831113121713634784568818058961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (794304069605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794304069604 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1893815697381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1893815697380 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-305207558171 : Int) * 1 < (0 : Int) * 1893815697381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305207558170 rfl
  have hBridge16 : q11EdgeS001G012082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G012082E0LogY) = N3.frac (305207558171) (1893815697381) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-305207558171) (1893815697381))
  have hInt18 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-305207558171 : Int) * (25609332559112449073513904880769631052929354890770759607938495833122690701553420316561448636549265720867818816979654607484748 : Int) * (48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965 : Int) = (-7816161856755797096734770179274857988837144062778419964065745620378034730874406331330941569435638654209101060185206336137389397205275908 : Int) * 1893815697381 * 25386062211129796276040530585677535267171659803353864219511023672673486693312000602725452022421185515322427553007891135449265 := rfl
  have hBridge22 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogH0) = N3.frac (-7816161856755797096734770179274857988837144062778419964065745620378034730874406331330941569435638654209101060185206336137389397205275908) (48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7816161856755797096734770179274857988837144062778419964065745620378034730874406331330941569435638654209101060185206336137389397205275908 : Int) * (48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965 : Int) = (-15632323713511594193469540358549715977674288125556839928131491240756069461748812662661883138871277308418202120370412672274778794410551816 : Int) * 1 * 48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogH0)) = N3.frac (-15632323713511594193469540358549715977674288125556839928131491240756069461748812662661883138871277308418202120370412672274778794410551816) (48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2128396538371821413983279221818360435711822404872313492179649250990142903891320187517073028831177570117613283585801619831113121713634784568818058961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4030790774619937297401933444541185259467603964829680908451057935999871788289788999555409348939822469267732826845314215010378936039607193314535869718132991281141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305207558171 : Int) * (653346263346858872349420205402361495455564263141523301958547748523924510909080443105694768241222742559546779063841846840604173222930335441 : Int) * (4030790774619937297401933444541185259467603964829680908451057935999871788289788999555409348939822469267732826845314215010378936039607193314535869718132991281141 : Int) = (199406217676241914432713130778464014585024681988395224388065460188296769548495893431299791879353353559911031002523195392347770763722870905189550438411 : Int) * 1893815697381 * 2128396538371821413983279221818360435711822404872313492179649250990142903891320187517073028831177570117613283585801619831113121713634784568818058961 := rfl
  have hBridge32 : ((-q11EdgeS001G012082E0LogY) * q11EdgeS001G012082E0LogP6) = N3.frac (199406217676241914432713130778464014585024681988395224388065460188296769548495893431299791879353353559911031002523195392347770763722870905189550438411) (4030790774619937297401933444541185259467603964829680908451057935999871788289788999555409348939822469267732826845314215010378936039607193314535869718132991281141) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1893815697381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-305207558171 : Int) * (-305207558171 : Int) * (3586537895646683370259161 : Int) = (93151653564704348865241 : Int) * 1893815697381 * 1893815697381 := rfl
  have hBridge37 : (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) = N3.frac (93151653564704348865241) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G012082E0LogY ^ 2) = (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogY) := pow_two q11EdgeS001G012082E0LogY
  have hBridge39 : (q11EdgeS001G012082E0LogY ^ 2) = N3.frac (93151653564704348865241) (3586537895646683370259161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3586537895646683370259161 - (93151653564704348865241 : Int) * 1) * (3586537895646683370259161 : Int) = (3493386242081979021393920 : Int) * 1 * 3586537895646683370259161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G012082E0LogY ^ 2)) = N3.frac (3493386242081979021393920) (3586537895646683370259161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4030790774619937297401933444541185259467603964829680908451057935999871788289788999555409348939822469267732826845314215010378936039607193314535869718132991281141 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3586537895646683370259161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3926100726235128199356412360273380019523226318412663190999538738032239665947042534426899126859709101212567211172330861754577850864479803806476637848443834859520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3493386242081979021393920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (199406217676241914432713130778464014585024681988395224388065460188296769548495893431299791879353353559911031002523195392347770763722870905189550438411 : Int) * 3586537895646683370259161 * (3926100726235128199356412360273380019523226318412663190999538738032239665947042534426899126859709101212567211172330861754577850864479803806476637848443834859520 : Int) = (199406217676241914432713130778464014585024681988395224388065460188296769548495893431299791879353353559911031002523195392347770763722870905189550438411 : Int) * 4030790774619937297401933444541185259467603964829680908451057935999871788289788999555409348939822469267732826845314215010378936039607193314535869718132991281141 * (3493386242081979021393920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G012082E0LogY) * q11EdgeS001G012082E0LogP6) / ((1 : Rat) - (q11EdgeS001G012082E0LogY ^ 2))) = N3.frac (199406217676241914432713130778464014585024681988395224388065460188296769548495893431299791879353353559911031002523195392347770763722870905189550438411) (3926100726235128199356412360273380019523226318412663190999538738032239665947042534426899126859709101212567211172330861754577850864479803806476637848443834859520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3926100726235128199356412360273380019523226318412663190999538738032239665947042534426899126859709101212567211172330861754577850864479803806476637848443834859520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1963050363117564099678206180136690009761613159206331595499769369016119832973521267213449563429854550606283605586165430877288925432239901903238318924221917429760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (199406217676241914432713130778464014585024681988395224388065460188296769548495893431299791879353353559911031002523195392347770763722870905189550438411 : Int) * (1963050363117564099678206180136690009761613159206331595499769369016119832973521267213449563429854550606283605586165430877288925432239901903238318924221917429760 : Int) = (199406217676241914432713130778464014585024681988395224388065460188296769548495893431299791879353353559911031002523195392347770763722870905189550438411 : Int) * 1 * 3926100726235128199356412360273380019523226318412663190999538738032239665947042534426899126859709101212567211172330861754577850864479803806476637848443834859520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G012082E0LogY) * q11EdgeS001G012082E0LogP6) / ((1 : Rat) - (q11EdgeS001G012082E0LogY ^ 2)))) = N3.frac (199406217676241914432713130778464014585024681988395224388065460188296769548495893431299791879353353559911031002523195392347770763722870905189550438411) (1963050363117564099678206180136690009761613159206331595499769369016119832973521267213449563429854550606283605586165430877288925432239901903238318924221917429760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G012082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G012082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G012082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G012082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((397152034803 : Int) * 1099511627776 - (794304069605 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G012082E0LogUp - q11EdgeS001G012082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (794304069605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (794304069605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (794304069605 : Int) = (1 : Int) * 1099511627776 * (794304069605 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G012082E0LogUp - q11EdgeS001G012082E0LogDown) / q11EdgeS001G012082E0LogDown) = N3.frac (1) (794304069605) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1963050363117564099678206180136690009761613159206331595499769369016119832973521267213449563429854550606283605586165430877288925432239901903238318924221917429760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (30230975592010487135044375174105026150328842651777506570696448282848245427792227515087123276819760079336767526026947635510249451656494489309870111433017528418304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15632323713511594193469540358549715977674288125556839928131491240756069461748812662661883138871277308418202120370412672274778794410551816 : Int) * 1963050363117564099678206180136690009761613159206331595499769369016119832973521267213449563429854550606283605586165430877288925432239901903238318924221917429760 - (199406217676241914432713130778464014585024681988395224388065460188296769548495893431299791879353353559911031002523195392347770763722870905189550438411 : Int) * 48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965) * (30230975592010487135044375174105026150328842651777506570696448282848245427792227515087123276819760079336767526026947635510249451656494489309870111433017528418304 : Int) = (-9829754029730445299572166604339773535872009423772128098288329574912975850542133468542293685394575004624162303033537149245781262309016718532552267975057284076099 : Int) * 48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965 * 1963050363117564099678206180136690009761613159206331595499769369016119832973521267213449563429854550606283605586165430877288925432239901903238318924221917429760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082E0LogY) * q11EdgeS001G012082E0LogP6) / ((1 : Rat) - (q11EdgeS001G012082E0LogY ^ 2))))) = N3.frac (-9829754029730445299572166604339773535872009423772128098288329574912975850542133468542293685394575004624162303033537149245781262309016718532552267975057284076099) (30230975592010487135044375174105026150328842651777506570696448282848245427792227515087123276819760079336767526026947635510249451656494489309870111433017528418304) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G012082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30230975592010487135044375174105026150328842651777506570696448282848245427792227515087123276819760079336767526026947635510249451656494489309870111433017528418304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14415252491002315108797252261211884570278569532288316045139526502060053552528489835303842199716453590076812518132661645655750966861960644392905288425930752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9829754029730445299572166604339773535872009423772128098288329574912975850542133468542293685394575004624162303033537149245781262309016718532552267975057284076099 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 30230975592010487135044375174105026150328842651777506570696448282848245427792227515087123276819760079336767526026947635510249451656494489309870111433017528418304) * (14415252491002315108797252261211884570278569532288316045139526502060053552528489835303842199716453590076812518132661645655750966861960644392905288425930752000000000000000000000 : Int) = (25288482886221567492586592575007873404778045171670939620632171545129516203351637018119273317763669030206774827957974054792538131029724708064760562794542382755459137729966865377 : Int) * 30230975592010487135044375174105026150328842651777506570696448282848245427792227515087123276819760079336767526026947635510249451656494489309870111433017528418304 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082E0LogY) * q11EdgeS001G012082E0LogP6) / ((1 : Rat) - (q11EdgeS001G012082E0LogY ^ 2))))) + ((q11EdgeS001G012082E0LogK : Rat) * L2.lo)) = N3.frac (25288482886221567492586592575007873404778045171670939620632171545129516203351637018119273317763669030206774827957974054792538131029724708064760562794542382755459137729966865377) (14415252491002315108797252261211884570278569532288316045139526502060053552528489835303842199716453590076812518132661645655750966861960644392905288425930752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1963050363117564099678206180136690009761613159206331595499769369016119832973521267213449563429854550606283605586165430877288925432239901903238318924221917429760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (151154877960052435675221875870525130751644213258887532853482241414241227138961137575435616384098800396683837630134738177551247258282472446549350557165087642091520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15632323713511594193469540358549715977674288125556839928131491240756069461748812662661883138871277308418202120370412672274778794410551816 : Int) * 1963050363117564099678206180136690009761613159206331595499769369016119832973521267213449563429854550606283605586165430877288925432239901903238318924221917429760 + (199406217676241914432713130778464014585024681988395224388065460188296769548495893431299791879353353559911031002523195392347770763722870905189550438411 : Int) * 48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965) * (151154877960052435675221875870525130751644213258887532853482241414241227138961137575435616384098800396683837630134738177551247258282472446549350557165087642091520 : Int) = (-49148770117943668975719578199061045539476588872766839465228783318802798383712964832243100838552707073700395066941386971840334221123526895049439220476095652865201 : Int) * 48076523110128225994418154212536161822383919065927883689594452563481339074803490090066794251120034294809118997369488694876977726718874965 * 1963050363117564099678206180136690009761613159206331595499769369016119832973521267213449563429854550606283605586165430877288925432239901903238318924221917429760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082E0LogY) * q11EdgeS001G012082E0LogP6) / ((1 : Rat) - (q11EdgeS001G012082E0LogY ^ 2))))) = N3.frac (-49148770117943668975719578199061045539476588872766839465228783318802798383712964832243100838552707073700395066941386971840334221123526895049439220476095652865201) (151154877960052435675221875870525130751644213258887532853482241414241227138961137575435616384098800396683837630134738177551247258282472446549350557165087642091520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (151154877960052435675221875870525130751644213258887532853482241414241227138961137575435616384098800396683837630134738177551247258282472446549350557165087642091520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (794304069605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (151154877960052435675221875870525130751644213258887532853482241414241227138961137575435616384098800396683837630134738177551247258282472446549350557165087642091520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-49148770117943668975719578199061045539476588872766839465228783318802798383712964832243100838552707073700395066941386971840334221123526895049439220476095652865201 : Int) * 794304069605 + (1 : Int) * 151154877960052435675221875870525130751644213258887532853482241414241227138961137575435616384098800396683837630134738177551247258282472446549350557165087642091520) * (151154877960052435675221875870525130751644213258887532853482241414241227138961137575435616384098800396683837630134738177551247258282472446549350557165087642091520 : Int) = (-49148770117753370469462118954710304295774957176464705783226838726923456313608022093084766273374188260836180822794245104534711859446251238988900141794977618764977 : Int) * 151154877960052435675221875870525130751644213258887532853482241414241227138961137575435616384098800396683837630134738177551247258282472446549350557165087642091520 * 794304069605 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082E0LogY) * q11EdgeS001G012082E0LogP6) / ((1 : Rat) - (q11EdgeS001G012082E0LogY ^ 2))))) + ((q11EdgeS001G012082E0LogUp - q11EdgeS001G012082E0LogDown) / q11EdgeS001G012082E0LogDown)) = N3.frac (-49148770117753370469462118954710304295774957176464705783226838726923456313608022093084766273374188260836180822794245104534711859446251238988900141794977618764977) (151154877960052435675221875870525130751644213258887532853482241414241227138961137575435616384098800396683837630134738177551247258282472446549350557165087642091520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G012082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (151154877960052435675221875870525130751644213258887532853482241414241227138961137575435616384098800396683837630134738177551247258282472446549350557165087642091520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14415252491002315108797252261211884570278569532288316045139526502060053552528489835303842199716453590076812518132661645655750966861960644392905288425930752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-49148770117753370469462118954710304295774957176464705783226838726923456313608022093084766273374188260836180822794245104534711859446251238988900141794977618764977 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 151154877960052435675221875870525130751644213258887532853482241414241227138961137575435616384098800396683837630134738177551247258282472446549350557165087642091520) * (14415252491002315108797252261211884570278569532288316045139526502060053552528489835303842199716453590076812518132661645655750966861960644392905288425930752000000000000000000000 : Int) = (25288482889168312032691666379946067745542162943774011796656583870742355476581530890749337884854234728354637981561121279493870792180584213547101846578946776805596281024443876383 : Int) * 151154877960052435675221875870525130751644213258887532853482241414241227138961137575435616384098800396683837630134738177551247258282472446549350557165087642091520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082E0LogY) * q11EdgeS001G012082E0LogP6) / ((1 : Rat) - (q11EdgeS001G012082E0LogY ^ 2))))) + ((q11EdgeS001G012082E0LogUp - q11EdgeS001G012082E0LogDown) / q11EdgeS001G012082E0LogDown)) + ((q11EdgeS001G012082E0LogK : Rat) * L2.hi)) = N3.frac (25288482889168312032691666379946067745542162943774011796656583870742355476581530890749337884854234728354637981561121279493870792180584213547101846578946776805596281024443876383) (14415252491002315108797252261211884570278569532288316045139526502060053552528489835303842199716453590076812518132661645655750966861960644392905288425930752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14415252491002315108797252261211884570278569532288316045139526502060053552528489835303842199716453590076812518132661645655750966861960644392905288425930752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1928858408797 : Int) * 14415252491002315108797252261211884570278569532288316045139526502060053552528489835303842199716453590076812518132661645655750966861960644392905288425930752000000000000000000000 ≤ (25288482886221567492586592575007873404778045171670939620632171545129516203351637018119273317763669030206774827957974054792538131029724708064760562794542382755459137729966865377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13278195574271281733256388210490035612206383054219735125457167623815884973063351367116875141311602220117955510175356853585703914115226512750027616046883331729245685209525911552 rfl
  have hInt115 : (25288482886221567492586592575007873404778045171670939620632171545129516203351637018119273317763669030206774827957974054792538131029724708064760562794542382755459137729966865377 : Int) * 1099511627776 < ((1928858408797 : Int)+1) * 14415252491002315108797252261211884570278569532288316045139526502060053552528489835303842199716453590076812518132661645655750966861960644392905288425930752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1137056916731033375540864050721848958072186478068580919682358878244168579465138468186967058404851369958857007957304792070047052746734131642877672379047420270754314790474088447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082E0LogY) * q11EdgeS001G012082E0LogP6) / ((1 : Rat) - (q11EdgeS001G012082E0LogY ^ 2))))) + ((q11EdgeS001G012082E0LogK : Rat) * L2.lo))) = N3.frac (1928858408797) 1099511627776 := root129_rdn_cert (1928858408797 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14415252491002315108797252261211884570278569532288316045139526502060053552528489835303842199716453590076812518132661645655750966861960644392905288425930752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1928858409023 : Int)-1) * 14415252491002315108797252261211884570278569532288316045139526502060053552528489835303842199716453590076812518132661645655750966861960644392905288425930752000000000000000000000 < (25288482889168312032691666379946067745542162943774011796656583870742355476581530890749337884854234728354637981561121279493870792180584213547101846578946776805596281024443876383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9826271029720595598086596125602370557147729400364621417434350734365268613363844861481031388336428807124263478265596279497108744545542481702366464925683911478227367027653214207 rfl
  have hInt119 : (25288482889168312032691666379946067745542162943774011796656583870742355476581530890749337884854234728354637981561121279493870792180584213547101846578946776805596281024443876383 : Int) * 1099511627776 ≤ (1928858409023 : Int) * 14415252491002315108797252261211884570278569532288316045139526502060053552528489835303842199716453590076812518132661645655750966861960644392905288425930752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4588981461281719510710656135609514013130840131923694627705175767694784939164644973822810811380024782952549039867065366158642222316418162690538823500246840521772632972346785792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082E0LogY) * q11EdgeS001G012082E0LogP6) / ((1 : Rat) - (q11EdgeS001G012082E0LogY ^ 2))))) + ((q11EdgeS001G012082E0LogUp - q11EdgeS001G012082E0LogDown) / q11EdgeS001G012082E0LogDown)) + ((q11EdgeS001G012082E0LogK : Rat) * L2.hi))) = N3.frac (1928858409023) 1099511627776 := root129_rup_cert (1928858409023 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G012082E0LogPositive.lo = N3.frac (1928858408797) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G012082E0LogPositive.hi = N3.frac (1928858409023) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1928858408797 : Int) * 1099511627776 = (1928858408797 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082E0LogY) * q11EdgeS001G012082E0LogP6) / ((1 : Rat) - (q11EdgeS001G012082E0LogY ^ 2))))) + ((q11EdgeS001G012082E0LogK : Rat) * L2.lo))) = q11EdgeS001G012082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1928858409023 : Int) * 1099511627776 = (1928858409023 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G012082E0LogY * q11EdgeS001G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082E0LogY) * q11EdgeS001G012082E0LogP6) / ((1 : Rat) - (q11EdgeS001G012082E0LogY ^ 2))))) + ((q11EdgeS001G012082E0LogUp - q11EdgeS001G012082E0LogDown) / q11EdgeS001G012082E0LogDown)) + ((q11EdgeS001G012082E0LogK : Rat) * L2.hi))) = q11EdgeS001G012082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G012082E0LogValue : QI := ⟨((1928858408797 : Rat) / 1099511627776), ((1928858409023 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082E0LogValue_exact : logI q11EdgeS001G012082E0LogArgument = q11EdgeS001G012082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082E0LogArgument q11EdgeS001G012082E0LogK q11EdgeS001G012082E0LogPositive q11EdgeS001G012082E0LogValue q11EdgeS001G012082E0LogK_exact q11EdgeS001G012082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082E0LogArgument = N3.frac (144952494820228718865028136788030224671613841) (25081225129749536167070217430032246025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt7 : (0 : Int) * 25081225129749536167070217430032246025000000 < (144952494820228718865028136788030224671613841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144952494820228718865028136788030224671613840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082E0LogPositive.lo = N3.frac (1928858408797) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G012082E0LogPositive.hi = N3.frac (1928858409023) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G012082E0LogValue.lo = N3.frac (1928858408797) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G012082E0LogValue.hi = N3.frac (1928858409023) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1928858408797 : Int) * 1099511627776 = (1928858408797 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G012082E0LogPositive.lo = q11EdgeS001G012082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1928858409023 : Int) * 1099511627776 = (1928858409023 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G012082E0LogPositive.hi = q11EdgeS001G012082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082E0AtanMagnitude : Rat := ((12030780987892386007721 : Rat) / 461306450850000000000)
def q11EdgeS001G012082E0AtanReduced : Rat := ((461306450850000000000 : Rat) / 12030780987892386007721)
def q11EdgeS001G012082E0AtanRatio : Rat := ((461306450850000000000 : Rat) / 12030780987892386007721)
def q11EdgeS001G012082E0AtanDown : Rat := ((42159507947 : Rat) / 1099511627776)
def q11EdgeS001G012082E0AtanUp : Rat := ((10539876987 : Rat) / 274877906944)
def q11EdgeS001G012082E0AtanIndex : Nat := 0
theorem q11EdgeS001G012082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082E0AtanArgument = q11EdgeS001G012082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082E0AtanArgument = N3.frac (12030780987892386007721) (461306450850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt5 : (0 : Int) * 461306450850000000000 ≤ (12030780987892386007721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030780987892386007721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082E0AtanMagnitude = N3.frac (12030780987892386007721) (461306450850000000000) := rfl
  have hInt8 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12030780987892386007721 : Int) * 461306450850000000000 = (12030780987892386007721 : Int) * 461306450850000000000 := rfl
  have hBridge11 : q11EdgeS001G012082E0AtanArgument = q11EdgeS001G012082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082E0AtanMagnitude = q11EdgeS001G012082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G012082E0AtanMagnitude = N3.frac (12030780987892386007721) (461306450850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt5 : (1 : Int) * 461306450850000000000 < (12030780987892386007721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11569474537042386007720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12030780987892386007721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12030780987892386007721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 461306450850000000000 * (12030780987892386007721 : Int) = (461306450850000000000 : Int) * 1 * (12030780987892386007721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082E0AtanMagnitude) = N3.frac (461306450850000000000) (12030780987892386007721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082E0AtanReduced = N3.frac (461306450850000000000) (12030780987892386007721) := rfl
  have hInt14 : (12030780987892386007721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12030780987892386007721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (461306450850000000000 : Int) * 12030780987892386007721 = (461306450850000000000 : Int) * 12030780987892386007721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082E0AtanMagnitude) = q11EdgeS001G012082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082E0AtanIndex_exact : atIdx q11EdgeS001G012082E0AtanReduced = q11EdgeS001G012082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G012082E0AtanReduced = N3.frac (461306450850000000000) (12030780987892386007721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12030780987892386007721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12030780987892386007720 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (461306450850000000000 : Int) * 8 < (1 : Int) * 12030780987892386007721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8340329381092386007720 rfl
  have hBridge13 : q11EdgeS001G012082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082E0AtanIndex]
theorem q11EdgeS001G012082E0AtanRatio_exact : (q11EdgeS001G012082E0AtanReduced - (q11EdgeS001G012082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082E0AtanReduced * ((q11EdgeS001G012082E0AtanIndex : Rat) / 4)) = q11EdgeS001G012082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G012082E0AtanReduced = N3.frac (461306450850000000000) (12030780987892386007721) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12030780987892386007721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12030780987892386007721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((461306450850000000000 : Int) * 1 - (0 : Int) * 12030780987892386007721) * (12030780987892386007721 : Int) = (461306450850000000000 : Int) * 12030780987892386007721 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082E0AtanReduced - ((q11EdgeS001G012082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (461306450850000000000) (12030780987892386007721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12030780987892386007721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (461306450850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12030780987892386007721 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082E0AtanReduced * ((q11EdgeS001G012082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082E0AtanReduced * ((q11EdgeS001G012082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12030780987892386007721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12030780987892386007721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (461306450850000000000 : Int) * 1 * (12030780987892386007721 : Int) = (461306450850000000000 : Int) * 12030780987892386007721 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082E0AtanReduced - ((q11EdgeS001G012082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082E0AtanReduced * ((q11EdgeS001G012082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (461306450850000000000) (12030780987892386007721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082E0AtanRatio = N3.frac (461306450850000000000) (12030780987892386007721) := rfl
  have hInt35 : (12030780987892386007721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12030780987892386007721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (461306450850000000000 : Int) * 12030780987892386007721 = (461306450850000000000 : Int) * 12030780987892386007721 := rfl
  have hBridge38 : ((q11EdgeS001G012082E0AtanReduced - ((q11EdgeS001G012082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082E0AtanReduced * ((q11EdgeS001G012082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082E0AtanDown_exact : rdn q11EdgeS001G012082E0AtanRatio = q11EdgeS001G012082E0AtanDown := by
  have hBridge1 : q11EdgeS001G012082E0AtanRatio = N3.frac (461306450850000000000) (12030780987892386007721) := rfl
  have hInt2 : 0 < (12030780987892386007721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42159507947 : Int) * 12030780987892386007721 ≤ (461306450850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9987280136294897141213 rfl
  have hInt4 : (461306450850000000000 : Int) * 1099511627776 < ((42159507947 : Int)+1) * 12030780987892386007721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2043500851597488866507 rfl
  have hBridge5 : (rdn q11EdgeS001G012082E0AtanRatio) = N3.frac (42159507947) 1099511627776 := root129_rdn_cert (42159507947 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42159507947 : Int) * 1099511627776 = (42159507947 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082E0AtanRatio) = q11EdgeS001G012082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082E0AtanUp_exact : rup q11EdgeS001G012082E0AtanRatio = q11EdgeS001G012082E0AtanUp := by
  have hBridge1 : q11EdgeS001G012082E0AtanRatio = N3.frac (461306450850000000000) (12030780987892386007721) := rfl
  have hInt2 : 0 < (12030780987892386007721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42159507948 : Int)-1) * 12030780987892386007721 < (461306450850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9987280136294897141212 rfl
  have hInt4 : (461306450850000000000 : Int) * 1099511627776 ≤ (42159507948 : Int) * 12030780987892386007721 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2043500851597488866508 rfl
  have hBridge5 : (rup q11EdgeS001G012082E0AtanRatio) = N3.frac (42159507948) 1099511627776 := root129_rup_cert (42159507948 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082E0AtanUp = N3.frac (10539876987) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42159507948 : Int) * 274877906944 = (10539876987 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082E0AtanRatio) = q11EdgeS001G012082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082E0AtanH0 : Rat := ((8943114670901746543016507260592786424753779620594745513726001045251954774235703865893299740814081535310264632459308052826173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G012082E0AtanH1 : Rat := ((2464890986862176938764663315100350424540272532426529492595597698590604178620789638988287505857814363 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G012082E0AtanH2 : Rat := ((1223140618963872148770420164216421170646509167525922261965746920936975937613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G012082E0AtanH3 : Rat := ((144523405537404049330836121259446994176146953993359 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G012082E0AtanH4 : Rat := ((13282187198767922516374655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G012082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082E0AtanP1 : Rat := ((1777424110333156154809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G012082E0AtanP2 : Rat := ((3159236467993611664015811113467118373826481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G012082E0AtanP3 : Rat := ((5615303068455607771408040155442281551805134239538573437739697129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G012082E0AtanP4 : Rat := ((9980775060700750495977868407366659453520476795679731759352861042133002049753896843361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G012082E0AtanP5 : Rat := ((17740070232701384067882146937921288381809196908258950374799462190169479376921923318298458410807793739873049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G012082E0AtanP6 : Rat := ((31531628550606964057391999570811881962107942069263674424129983553567175828446849362759617302139125361934555081756276588650842641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G012082E0AtanH6_exact : hsum (-q11EdgeS001G012082E0AtanDown ^ 2) 6 0 = q11EdgeS001G012082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42159507947 : Int) * (42159507947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0AtanDown ^ 2) = (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) := pow_two q11EdgeS001G012082E0AtanDown
  have hBridge8 : (q11EdgeS001G012082E0AtanDown ^ 2) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E0AtanDown ^ 2)) = N3.frac (-1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082E0AtanH5_exact : hsum (-q11EdgeS001G012082E0AtanDown ^ 2) 5 1 = q11EdgeS001G012082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42159507947 : Int) * (42159507947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0AtanDown ^ 2) = (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) := pow_two q11EdgeS001G012082E0AtanDown
  have hBridge8 : (q11EdgeS001G012082E0AtanDown ^ 2) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E0AtanDown ^ 2)) = N3.frac (-1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1777424110333156154809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH6)) = q11EdgeS001G012082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082E0AtanDown ^ 2) 5 0 q11EdgeS001G012082E0AtanH6 q11EdgeS001G012082E0AtanH5 q11EdgeS001G012082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_66a8e7ed6fa09d32 : q11EdgeS001G012082E0AtanH4 = N3.frac (13282187198767922516374655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanH4_exact : hsum (-q11EdgeS001G012082E0AtanDown ^ 2) 4 2 = q11EdgeS001G012082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42159507947 : Int) * (42159507947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0AtanDown ^ 2) = (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) := pow_two q11EdgeS001G012082E0AtanDown
  have hBridge8 : (q11EdgeS001G012082E0AtanDown ^ 2) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E0AtanDown ^ 2)) = N3.frac (-1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E0AtanH4 = N3.frac (13282187198767922516374655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66a8e7ed6fa09d32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1777424110333156154809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1777424110333156154809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH5) = N3.frac (-1777424110333156154809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1777424110333156154809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282187198767922516374655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH5)) = N3.frac (13282187198767922516374655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282187198767922516374655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282187198767922516374655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH5)) = q11EdgeS001G012082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082E0AtanDown ^ 2) 4 1 q11EdgeS001G012082E0AtanH5 q11EdgeS001G012082E0AtanH4 q11EdgeS001G012082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e887392eec7e8128 : q11EdgeS001G012082E0AtanH3 = N3.frac (144523405537404049330836121259446994176146953993359) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanH3_exact : hsum (-q11EdgeS001G012082E0AtanDown ^ 2) 3 3 = q11EdgeS001G012082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42159507947 : Int) * (42159507947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0AtanDown ^ 2) = (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) := pow_two q11EdgeS001G012082E0AtanDown
  have hBridge8 : (q11EdgeS001G012082E0AtanDown ^ 2) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E0AtanDown ^ 2)) = N3.frac (-1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E0AtanH3 = N3.frac (144523405537404049330836121259446994176146953993359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e887392eec7e8128
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082E0AtanH4 = N3.frac (13282187198767922516374655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_66a8e7ed6fa09d32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1777424110333156154809 : Int) * (13282187198767922516374655 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-23608079765048510189811025637860681398623965895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH4) = N3.frac (-23608079765048510189811025637860681398623965895) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-23608079765048510189811025637860681398623965895 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144523405537404049330836121259446994176146953993359 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH4)) = N3.frac (144523405537404049330836121259446994176146953993359) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144523405537404049330836121259446994176146953993359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144523405537404049330836121259446994176146953993359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH4)) = q11EdgeS001G012082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082E0AtanDown ^ 2) 3 2 q11EdgeS001G012082E0AtanH4 q11EdgeS001G012082E0AtanH3 q11EdgeS001G012082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9f7e02cdc1ec847c : q11EdgeS001G012082E0AtanH2 = N3.frac (1223140618963872148770420164216421170646509167525922261965746920936975937613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanH2_exact : hsum (-q11EdgeS001G012082E0AtanDown ^ 2) 2 4 = q11EdgeS001G012082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42159507947 : Int) * (42159507947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0AtanDown ^ 2) = (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) := pow_two q11EdgeS001G012082E0AtanDown
  have hBridge8 : (q11EdgeS001G012082E0AtanDown ^ 2) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E0AtanDown ^ 2)) = N3.frac (-1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E0AtanH2 = N3.frac (1223140618963872148770420164216421170646509167525922261965746920936975937613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f7e02cdc1ec847c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082E0AtanH3 = N3.frac (144523405537404049330836121259446994176146953993359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e887392eec7e8128
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1777424110333156154809 : Int) * (144523405537404049330836121259446994176146953993359 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-256879385509638326161000759684272164387434601776335202505235311761913431 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH3) = N3.frac (-256879385509638326161000759684272164387434601776335202505235311761913431) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-256879385509638326161000759684272164387434601776335202505235311761913431 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223140618963872148770420164216421170646509167525922261965746920936975937613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH3)) = N3.frac (1223140618963872148770420164216421170646509167525922261965746920936975937613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223140618963872148770420164216421170646509167525922261965746920936975937613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223140618963872148770420164216421170646509167525922261965746920936975937613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH3)) = q11EdgeS001G012082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082E0AtanDown ^ 2) 2 3 q11EdgeS001G012082E0AtanH3 q11EdgeS001G012082E0AtanH2 q11EdgeS001G012082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9ee6c416aea07183 : q11EdgeS001G012082E0AtanH1 = N3.frac (2464890986862176938764663315100350424540272532426529492595597698590604178620789638988287505857814363) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanH1_exact : hsum (-q11EdgeS001G012082E0AtanDown ^ 2) 1 5 = q11EdgeS001G012082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42159507947 : Int) * (42159507947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0AtanDown ^ 2) = (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) := pow_two q11EdgeS001G012082E0AtanDown
  have hBridge8 : (q11EdgeS001G012082E0AtanDown ^ 2) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E0AtanDown ^ 2)) = N3.frac (-1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E0AtanH1 = N3.frac (2464890986862176938764663315100350424540272532426529492595597698590604178620789638988287505857814363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ee6c416aea07183
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082E0AtanH2 = N3.frac (1223140618963872148770420164216421170646509167525922261965746920936975937613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f7e02cdc1ec847c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1777424110333156154809 : Int) * (1223140618963872148770420164216421170646509167525922261965746920936975937613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2174039626474206401586755525482267825851190895404456693235358444059604655850196288233704553930917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH2) = N3.frac (-2174039626474206401586755525482267825851190895404456693235358444059604655850196288233704553930917) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2174039626474206401586755525482267825851190895404456693235358444059604655850196288233704553930917 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464890986862176938764663315100350424540272532426529492595597698590604178620789638988287505857814363 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH2)) = N3.frac (2464890986862176938764663315100350424540272532426529492595597698590604178620789638988287505857814363) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464890986862176938764663315100350424540272532426529492595597698590604178620789638988287505857814363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464890986862176938764663315100350424540272532426529492595597698590604178620789638988287505857814363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH2)) = q11EdgeS001G012082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082E0AtanDown ^ 2) 1 4 q11EdgeS001G012082E0AtanH2 q11EdgeS001G012082E0AtanH1 q11EdgeS001G012082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8defa0382e06e4f2 : q11EdgeS001G012082E0AtanH0 = N3.frac (8943114670901746543016507260592786424753779620594745513726001045251954774235703865893299740814081535310264632459308052826173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanH0_exact : hsum (-q11EdgeS001G012082E0AtanDown ^ 2) 0 6 = q11EdgeS001G012082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42159507947 : Int) * (42159507947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082E0AtanDown ^ 2) = (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) := pow_two q11EdgeS001G012082E0AtanDown
  have hBridge8 : (q11EdgeS001G012082E0AtanDown ^ 2) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082E0AtanDown ^ 2)) = N3.frac (-1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082E0AtanH0 = N3.frac (8943114670901746543016507260592786424753779620594745513726001045251954774235703865893299740814081535310264632459308052826173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8defa0382e06e4f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082E0AtanH1 = N3.frac (2464890986862176938764663315100350424540272532426529492595597698590604178620789638988287505857814363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ee6c416aea07183
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1777424110333156154809 : Int) * (2464890986862176938764663315100350424540272532426529492595597698590604178620789638988287505857814363 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4381156669391720141252670397649719798650951558513958232233625161389236052650873498421408301596050615139858426262011721667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH1) = N3.frac (-4381156669391720141252670397649719798650951558513958232233625161389236052650873498421408301596050615139858426262011721667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4381156669391720141252670397649719798650951558513958232233625161389236052650873498421408301596050615139858426262011721667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943114670901746543016507260592786424753779620594745513726001045251954774235703865893299740814081535310264632459308052826173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH1)) = N3.frac (8943114670901746543016507260592786424753779620594745513726001045251954774235703865893299740814081535310264632459308052826173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943114670901746543016507260592786424753779620594745513726001045251954774235703865893299740814081535310264632459308052826173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943114670901746543016507260592786424753779620594745513726001045251954774235703865893299740814081535310264632459308052826173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082E0AtanDown ^ 2)) * q11EdgeS001G012082E0AtanH1)) = q11EdgeS001G012082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082E0AtanDown ^ 2) 0 5 q11EdgeS001G012082E0AtanH1 q11EdgeS001G012082E0AtanH0 q11EdgeS001G012082E0AtanH1_exact hBridge33
theorem q11EdgeS001G012082E0AtanP0_exact : (q11EdgeS001G012082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G012082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_000cb9d88ee7db18 : q11EdgeS001G012082E0AtanP1 = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanP1_exact : (q11EdgeS001G012082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G012082E0AtanP1 = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_000cb9d88ee7db18
  have hBridge2 : q11EdgeS001G012082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42159507947 : Int) * (42159507947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E0AtanDown ^ 2) = (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) := pow_two q11EdgeS001G012082E0AtanDown
  have hBridge10 : (q11EdgeS001G012082E0AtanDown ^ 2) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1777424110333156154809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E0AtanP0 * (q11EdgeS001G012082E0AtanDown ^ 2)) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1777424110333156154809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1777424110333156154809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082E0AtanP0 * (q11EdgeS001G012082E0AtanDown ^ 2)) = q11EdgeS001G012082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E0AtanDown ^ 2) 0 q11EdgeS001G012082E0AtanP0 q11EdgeS001G012082E0AtanP1 q11EdgeS001G012082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_32321f80311b5acf : q11EdgeS001G012082E0AtanP2 = N3.frac (3159236467993611664015811113467118373826481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanP2_exact : (q11EdgeS001G012082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G012082E0AtanP2 = N3.frac (3159236467993611664015811113467118373826481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32321f80311b5acf
  have hBridge2 : q11EdgeS001G012082E0AtanP1 = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_000cb9d88ee7db18
  have hBridge3 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42159507947 : Int) * (42159507947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E0AtanDown ^ 2) = (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) := pow_two q11EdgeS001G012082E0AtanDown
  have hBridge10 : (q11EdgeS001G012082E0AtanDown ^ 2) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1777424110333156154809 : Int) * (1777424110333156154809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3159236467993611664015811113467118373826481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E0AtanP1 * (q11EdgeS001G012082E0AtanDown ^ 2)) = N3.frac (3159236467993611664015811113467118373826481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3159236467993611664015811113467118373826481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3159236467993611664015811113467118373826481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082E0AtanP1 * (q11EdgeS001G012082E0AtanDown ^ 2)) = q11EdgeS001G012082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E0AtanDown ^ 2) 1 q11EdgeS001G012082E0AtanP1 q11EdgeS001G012082E0AtanP2 q11EdgeS001G012082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_569537a0eae91a42 : q11EdgeS001G012082E0AtanP3 = N3.frac (5615303068455607771408040155442281551805134239538573437739697129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanP3_exact : (q11EdgeS001G012082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G012082E0AtanP3 = N3.frac (5615303068455607771408040155442281551805134239538573437739697129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_569537a0eae91a42
  have hBridge2 : q11EdgeS001G012082E0AtanP2 = N3.frac (3159236467993611664015811113467118373826481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_32321f80311b5acf
  have hBridge3 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42159507947 : Int) * (42159507947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E0AtanDown ^ 2) = (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) := pow_two q11EdgeS001G012082E0AtanDown
  have hBridge10 : (q11EdgeS001G012082E0AtanDown ^ 2) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3159236467993611664015811113467118373826481 : Int) * (1777424110333156154809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5615303068455607771408040155442281551805134239538573437739697129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E0AtanP2 * (q11EdgeS001G012082E0AtanDown ^ 2)) = N3.frac (5615303068455607771408040155442281551805134239538573437739697129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5615303068455607771408040155442281551805134239538573437739697129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5615303068455607771408040155442281551805134239538573437739697129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082E0AtanP2 * (q11EdgeS001G012082E0AtanDown ^ 2)) = q11EdgeS001G012082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E0AtanDown ^ 2) 2 q11EdgeS001G012082E0AtanP2 q11EdgeS001G012082E0AtanP3 q11EdgeS001G012082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5e33f08b40f06041 : q11EdgeS001G012082E0AtanP4 = N3.frac (9980775060700750495977868407366659453520476795679731759352861042133002049753896843361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanP4_exact : (q11EdgeS001G012082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G012082E0AtanP4 = N3.frac (9980775060700750495977868407366659453520476795679731759352861042133002049753896843361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5e33f08b40f06041
  have hBridge2 : q11EdgeS001G012082E0AtanP3 = N3.frac (5615303068455607771408040155442281551805134239538573437739697129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_569537a0eae91a42
  have hBridge3 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42159507947 : Int) * (42159507947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E0AtanDown ^ 2) = (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) := pow_two q11EdgeS001G012082E0AtanDown
  have hBridge10 : (q11EdgeS001G012082E0AtanDown ^ 2) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5615303068455607771408040155442281551805134239538573437739697129 : Int) * (1777424110333156154809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9980775060700750495977868407366659453520476795679731759352861042133002049753896843361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E0AtanP3 * (q11EdgeS001G012082E0AtanDown ^ 2)) = N3.frac (9980775060700750495977868407366659453520476795679731759352861042133002049753896843361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9980775060700750495977868407366659453520476795679731759352861042133002049753896843361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9980775060700750495977868407366659453520476795679731759352861042133002049753896843361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082E0AtanP3 * (q11EdgeS001G012082E0AtanDown ^ 2)) = q11EdgeS001G012082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E0AtanDown ^ 2) 3 q11EdgeS001G012082E0AtanP3 q11EdgeS001G012082E0AtanP4 q11EdgeS001G012082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5c4332f47d3c1416 : q11EdgeS001G012082E0AtanP5 = N3.frac (17740070232701384067882146937921288381809196908258950374799462190169479376921923318298458410807793739873049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanP5_exact : (q11EdgeS001G012082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G012082E0AtanP5 = N3.frac (17740070232701384067882146937921288381809196908258950374799462190169479376921923318298458410807793739873049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c4332f47d3c1416
  have hBridge2 : q11EdgeS001G012082E0AtanP4 = N3.frac (9980775060700750495977868407366659453520476795679731759352861042133002049753896843361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5e33f08b40f06041
  have hBridge3 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42159507947 : Int) * (42159507947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E0AtanDown ^ 2) = (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) := pow_two q11EdgeS001G012082E0AtanDown
  have hBridge10 : (q11EdgeS001G012082E0AtanDown ^ 2) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9980775060700750495977868407366659453520476795679731759352861042133002049753896843361 : Int) * (1777424110333156154809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17740070232701384067882146937921288381809196908258950374799462190169479376921923318298458410807793739873049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E0AtanP4 * (q11EdgeS001G012082E0AtanDown ^ 2)) = N3.frac (17740070232701384067882146937921288381809196908258950374799462190169479376921923318298458410807793739873049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17740070232701384067882146937921288381809196908258950374799462190169479376921923318298458410807793739873049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17740070232701384067882146937921288381809196908258950374799462190169479376921923318298458410807793739873049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082E0AtanP4 * (q11EdgeS001G012082E0AtanDown ^ 2)) = q11EdgeS001G012082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E0AtanDown ^ 2) 4 q11EdgeS001G012082E0AtanP4 q11EdgeS001G012082E0AtanP5 q11EdgeS001G012082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a2812015bdfd8549 : q11EdgeS001G012082E0AtanP6 = N3.frac (31531628550606964057391999570811881962107942069263674424129983553567175828446849362759617302139125361934555081756276588650842641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanP6_exact : (q11EdgeS001G012082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G012082E0AtanP6 = N3.frac (31531628550606964057391999570811881962107942069263674424129983553567175828446849362759617302139125361934555081756276588650842641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a2812015bdfd8549
  have hBridge2 : q11EdgeS001G012082E0AtanP5 = N3.frac (17740070232701384067882146937921288381809196908258950374799462190169479376921923318298458410807793739873049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5c4332f47d3c1416
  have hBridge3 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42159507947 : Int) * (42159507947 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1777424110333156154809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082E0AtanDown ^ 2) = (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanDown) := pow_two q11EdgeS001G012082E0AtanDown
  have hBridge10 : (q11EdgeS001G012082E0AtanDown ^ 2) = N3.frac (1777424110333156154809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17740070232701384067882146937921288381809196908258950374799462190169479376921923318298458410807793739873049 : Int) * (1777424110333156154809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (31531628550606964057391999570811881962107942069263674424129983553567175828446849362759617302139125361934555081756276588650842641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082E0AtanP5 * (q11EdgeS001G012082E0AtanDown ^ 2)) = N3.frac (31531628550606964057391999570811881962107942069263674424129983553567175828446849362759617302139125361934555081756276588650842641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31531628550606964057391999570811881962107942069263674424129983553567175828446849362759617302139125361934555081756276588650842641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (31531628550606964057391999570811881962107942069263674424129983553567175828446849362759617302139125361934555081756276588650842641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082E0AtanP5 * (q11EdgeS001G012082E0AtanDown ^ 2)) = q11EdgeS001G012082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082E0AtanDown ^ 2) 5 q11EdgeS001G012082E0AtanP5 q11EdgeS001G012082E0AtanP6 q11EdgeS001G012082E0AtanP5_exact hBridge19
def q11EdgeS001G012082E0AtanSeries : QI := ⟨((5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773 : Rat) / (45045 * 2 ^ 520)), ((5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G012082E0AtanShifted : QI := ⟨((5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773 : Rat) / (45045 * 2 ^ 520)), ((5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G012082E0AtanPositive : QI := ⟨((4519254044566833183086830370308764377035813788612484065818170931778314547214009503858031746049654315480288012182312878470781216638129546305294573157318668251861294401751468057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4519254044569515280968805476580125259531750769319234122960487024507054011487021335318463784269016649224536063365467168190396786462328546218619326450974782638541391843633280999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G012082E0AtanValue : QI := ⟨((842484980853 : Rat) / 549755813888), ((421242490427 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ed826db71526368f : q11EdgeS001G012082E0AtanSeries.lo = N3.frac (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa3e87567917071a : q11EdgeS001G012082E0AtanSeries.hi = N3.frac (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanSeries_exact : atser q11EdgeS001G012082E0AtanRatio = q11EdgeS001G012082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082E0AtanRatio q11EdgeS001G012082E0AtanDown q11EdgeS001G012082E0AtanUp q11EdgeS001G012082E0AtanH0 q11EdgeS001G012082E0AtanP6 q11EdgeS001G012082E0AtanSeries
    q11EdgeS001G012082E0AtanDown_exact q11EdgeS001G012082E0AtanUp_exact q11EdgeS001G012082E0AtanH0_exact q11EdgeS001G012082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082E0AtanDown = N3.frac (42159507947) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082E0AtanUp = N3.frac (10539876987) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G012082E0AtanH0 = N3.frac (8943114670901746543016507260592786424753779620594745513726001045251954774235703865893299740814081535310264632459308052826173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8defa0382e06e4f2
  have hBridge7 : q11EdgeS001G012082E0AtanP6 = N3.frac (31531628550606964057391999570811881962107942069263674424129983553567175828446849362759617302139125361934555081756276588650842641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a2812015bdfd8549
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (42159507947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42159507947 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (42159507947 : Int) * (8943114670901746543016507260592786424753779620594745513726001045251954774235703865893299740814081535310264632459308052826173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (377037314038814473036484215205144779205280689432750818352373938647830093921674747985267192676904310737419062882841232007246136403096831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanH0) = N3.frac (377037314038814473036484215205144779205280689432750818352373938647830093921674747985267192676904310737419062882841232007246136403096831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42159507947 : Int) * (31531628550606964057391999570811881962107942069263674424129983553567175828446849362759617302139125361934555081756276588650842641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1329357944461166392851161369999864126823515736540937506322528690187594649537751254376375971500213155796109126263212977556355250331485968027 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanP6) = N3.frac (1329357944461166392851161369999864126823515736540937506322528690187594649537751254376375971500213155796109126263212977556355250331485968027) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1329357944461166392851161369999864126823515736540937506322528690187594649537751254376375971500213155796109126263212977556355250331485968027 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1329357944461166392851161369999864126823515736540937506322528690187594649537751254376375971500213155796109126263212977556355250331485968027 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanP6) / (13 : Rat)) = N3.frac (1329357944461166392851161369999864126823515736540937506322528690187594649537751254376375971500213155796109126263212977556355250331485968027) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((377037314038814473036484215205144779205280689432750818352373938647830093921674747985267192676904310737419062882841232007246136403096831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1329357944461166392851161369999864126823515736540937506322528690187594649537751254376375971500213155796109126263212977556355250331485968027 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanH0) - ((q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanP6) / (13 : Rat))) = N3.frac (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((377037314038814473036484215205144779205280689432750818352373938647830093921674747985267192676904310737419062882841232007246136403096831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1329357944461166392851161369999864126823515736540937506322528690187594649537751254376375971500213155796109126263212977556355250331485968027 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5925531870695737535561559530419150705781062286366188030333328636221313592443590855010104752507135430859517266030308216361747086093548605340490790100430601680883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanH0) + ((q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanP6) / (13 : Rat))) = N3.frac (5925531870695737535561559530419150705781062286366188030333328636221313592443590855010104752507135430859517266030308216361747086093548605340490790100430601680883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10539876987 : Int) * 1099511627776 - (42159507947 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G012082E0AtanUp - q11EdgeS001G012082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5925531870695737535561559530419150705781062286366188030333328636221313592443590855010104752507135430859517266030308216361747086093548605340490790100430601680883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanH0) + ((q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G012082E0AtanUp - q11EdgeS001G012082E0AtanDown)) = N3.frac (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082E0AtanSeries.lo = N3.frac (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed826db71526368f
  have hBridge52 : q11EdgeS001G012082E0AtanSeries.hi = N3.frac (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa3e87567917071a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanH0) - ((q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanP6) / (13 : Rat))) = q11EdgeS001G012082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanH0) + ((q11EdgeS001G012082E0AtanDown * q11EdgeS001G012082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G012082E0AtanUp - q11EdgeS001G012082E0AtanDown)) = q11EdgeS001G012082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ce81b171916a7df8 : q11EdgeS001G012082E0AtanShifted.lo = N3.frac (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53d064b4574cecae : q11EdgeS001G012082E0AtanShifted.hi = N3.frac (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanShifted_exact : atanS q11EdgeS001G012082E0AtanReduced = q11EdgeS001G012082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082E0AtanReduced q11EdgeS001G012082E0AtanRatio q11EdgeS001G012082E0AtanIndex q11EdgeS001G012082E0AtanSeries q11EdgeS001G012082E0AtanShifted
    q11EdgeS001G012082E0AtanIndex_exact q11EdgeS001G012082E0AtanRatio_exact q11EdgeS001G012082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082E0AtanSeries.lo = N3.frac (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ed826db71526368f
  have hBridge5 : q11EdgeS001G012082E0AtanSeries.hi = N3.frac (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa3e87567917071a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082E0AtanSeries.lo) = N3.frac (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082E0AtanSeries.hi) = N3.frac (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082E0AtanShifted.lo = N3.frac (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce81b171916a7df8
  have hBridge17 : q11EdgeS001G012082E0AtanShifted.hi = N3.frac (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53d064b4574cecae
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082E0AtanSeries.lo) = q11EdgeS001G012082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082E0AtanSeries.hi) = q11EdgeS001G012082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2168dcaec18d9903 : q11EdgeS001G012082E0AtanPositive.lo = N3.frac (4519254044566833183086830370308764377035813788612484065818170931778314547214009503858031746049654315480288012182312878470781216638129546305294573157318668251861294401751468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_955c7ed780240c78 : q11EdgeS001G012082E0AtanPositive.hi = N3.frac (4519254044569515280968805476580125259531750769319234122960487024507054011487021335318463784269016649224536063365467168190396786462328546218619326450974782638541391843633280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082E0AtanPositive_exact : atanP q11EdgeS001G012082E0AtanMagnitude = q11EdgeS001G012082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082E0AtanMagnitude q11EdgeS001G012082E0AtanReduced q11EdgeS001G012082E0AtanShifted q11EdgeS001G012082E0AtanPositive
    q11EdgeS001G012082E0AtanReduced_exact q11EdgeS001G012082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082E0AtanMagnitude = N3.frac (12030780987892386007721) (461306450850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt7 : (1 : Int) * 461306450850000000000 < (12030780987892386007721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11569474537042386007720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082E0AtanShifted.lo = N3.frac (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce81b171916a7df8
  have hBridge24 : q11EdgeS001G012082E0AtanShifted.hi = N3.frac (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53d064b4574cecae
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5925531870836356699010543400481734752997095462608633633669672261711764317689915724985241094865454619272012261871202620474110847421874059404964330912052442658803 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4519254044566833183086830370308764377035813788612484065818170931778314547214009503858031746049654315480288012182312878470781216638129546305294573157318668251861294401751468057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082E0AtanShifted.hi) = N3.frac (4519254044566833183086830370308764377035813788612484065818170931778314547214009503858031746049654315480288012182312878470781216638129546305294573157318668251861294401751468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5925531870695737526349108975303267603322513992267129631446364581992616673628467032010073831210519238031231783533831046694710841089482670874948905303232843253773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4519254044569515280968805476580125259531750769319234122960487024507054011487021335318463784269016649224536063365467168190396786462328546218619326450974782638541391843633280999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082E0AtanShifted.lo) = N3.frac (4519254044569515280968805476580125259531750769319234122960487024507054011487021335318463784269016649224536063365467168190396786462328546218619326450974782638541391843633280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082E0AtanPositive.lo = N3.frac (4519254044566833183086830370308764377035813788612484065818170931778314547214009503858031746049654315480288012182312878470781216638129546305294573157318668251861294401751468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2168dcaec18d9903
  have hBridge46 : q11EdgeS001G012082E0AtanPositive.hi = N3.frac (4519254044569515280968805476580125259531750769319234122960487024507054011487021335318463784269016649224536063365467168190396786462328546218619326450974782638541391843633280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_955c7ed780240c78
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4519254044566833183086830370308764377035813788612484065818170931778314547214009503858031746049654315480288012182312878470781216638129546305294573157318668251861294401751468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4519254044566833183086830370308764377035813788612484065818170931778314547214009503858031746049654315480288012182312878470781216638129546305294573157318668251861294401751468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082E0AtanShifted.hi) = q11EdgeS001G012082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4519254044569515280968805476580125259531750769319234122960487024507054011487021335318463784269016649224536063365467168190396786462328546218619326450974782638541391843633280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4519254044569515280968805476580125259531750769319234122960487024507054011487021335318463784269016649224536063365467168190396786462328546218619326450974782638541391843633280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082E0AtanShifted.lo) = q11EdgeS001G012082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082E0AtanValue_exact : atanI q11EdgeS001G012082E0AtanArgument = q11EdgeS001G012082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082E0AtanArgument q11EdgeS001G012082E0AtanMagnitude q11EdgeS001G012082E0AtanPositive q11EdgeS001G012082E0AtanValue
    q11EdgeS001G012082E0AtanMagnitude_exact q11EdgeS001G012082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082E0AtanArgument = N3.frac (12030780987892386007721) (461306450850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt7 : (0 : Int) * 461306450850000000000 ≤ (12030780987892386007721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030780987892386007721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082E0AtanPositive.lo = N3.frac (4519254044566833183086830370308764377035813788612484065818170931778314547214009503858031746049654315480288012182312878470781216638129546305294573157318668251861294401751468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2168dcaec18d9903
  have hBridge10 : q11EdgeS001G012082E0AtanPositive.hi = N3.frac (4519254044569515280968805476580125259531750769319234122960487024507054011487021335318463784269016649224536063365467168190396786462328546218619326450974782638541391843633280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_955c7ed780240c78
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1684969961706 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4519254044566833183086830370308764377035813788612484065818170931778314547214009503858031746049654315480288012182312878470781216638129546305294573157318668251861294401751468057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 450408804964426220059573895061186490751414105868990646351647814093625522829104038258652773182619351353437113301969881134472697947809431291848347073441839040112748749737951232 rfl
  have hInt13 : (4519254044566833183086830370308764377035813788612484065818170931778314547214009503858031746049654315480288012182312878470781216638129546305294573157318668251861294401751468057 : Int) * 1099511627776 < ((1684969961706 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2498588793689207990635308702810797585480558713411206422493849379424181414351867268235685252993787703823796700428548986837731128474378719309895323431826999359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G012082E0AtanPositive.lo) = N3.frac (1684969961706) 1099511627776 := root129_rdn_cert (1684969961706 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1684969961708 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4519254044569515280968805476580125259531750769319234122960487024507054011487021335318463784269016649224536063365467168190396786462328546218619326450974782638541391843633280999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 450409014375803035699281181028737777712903525917775584402636600005253860814730410556838882886559929681939099343068827521097421576603686711556340242058831545878453218101428223 rfl
  have hInt17 : (4519254044569515280968805476580125259531750769319234122960487024507054011487021335318463784269016649224536063365467168190396786462328546218619326450974782638541391843633280999 : Int) * 1099511627776 ≤ (1684969961708 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2498588584277831174995601416843246298519069293362421484442860593512553076366240895937499143289847125495294714387450040451106404845584463890187330263210006854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G012082E0AtanPositive.hi) = N3.frac (1684969961708) 1099511627776 := root129_rup_cert (1684969961708 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082E0AtanValue.lo = N3.frac (842484980853) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G012082E0AtanValue.hi = N3.frac (421242490427) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684969961706 : Int) * 549755813888 = (842484980853 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082E0AtanPositive.lo) = q11EdgeS001G012082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684969961708 : Int) * 274877906944 = (421242490427 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082E0AtanPositive.hi) = q11EdgeS001G012082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082E0 : EV := ⟨⟨((-84648553533 : Rat) / 549755813888), ((-169297106793 : Rat) / 1099511627776)⟩, ⟨((1928858408797 : Rat) / 2199023255552), ((1928858409023 : Rat) / 2199023255552)⟩, ⟨((842484980853 : Rat) / 549755813888), ((421242490427 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G012082E0AtU_exact : edge q11EdgeS001G012082E0U q11EdgeS001G012082Y = q11EdgeS001G012082E0 := by
  refine q11Edge082_exact q11EdgeS001G012082E0U q11EdgeS001G012082Y q11EdgeS001G012082E0LogArgument q11EdgeS001G012082E0AtanArgument q11EdgeS001G012082E0LogValue q11EdgeS001G012082E0AtanValue q11EdgeS001G012082E0
    q11EdgeS001G012082E0LogArgument_exact q11EdgeS001G012082E0AtanArgument_exact q11EdgeS001G012082E0LogValue_exact q11EdgeS001G012082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082E0U = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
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
  have hInt18 : (0 : Int) * 5008115926149227645000 ≤ (12030780987892386007721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030780987892386007721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082E0LogValue.lo = N3.frac (1928858408797) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G012082E0LogValue.hi = N3.frac (1928858409023) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1928858408797 : Int) * (2199023255552 : Int) = (1928858408797 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.lo) = N3.frac (1928858408797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1928858409023 : Int) * (2199023255552 : Int) = (1928858409023 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.hi) = N3.frac (1928858409023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082E0AtanValue.lo = N3.frac (842484980853) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G012082E0AtanValue.hi = N3.frac (421242490427) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1928858408797 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-270164846755 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.lo) - (1 : Rat)) = N3.frac (-270164846755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2202592677620498836575651627008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12030780987892386007721 : Int) * (-270164846755 : Int) * (2202592677620498836575651627008000 : Int) = (-650058820387382795241450042359071 : Int) * 5008115926149227645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.lo) - (1 : Rat))) = N3.frac (-650058820387382795241450042359071) (2202592677620498836575651627008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (842484980853 : Int) * (4301938823477536790186819584 : Int) = (607255869393324430586015625 : Int) * 1001623185229845529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082E0AtanValue.lo) = N3.frac (607255869393324430586015625) (4301938823477536790186819584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2202592677620498836575651627008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2202592677620498836575651627008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-650058820387382795241450042359071 : Int) * 4301938823477536790186819584 + (607255869393324430586015625 : Int) * 2202592677620498836575651627008000) * (2202592677620498836575651627008000 : Int) = (-339143815258000686781410042359071 : Int) * 2202592677620498836575651627008000 * 4301938823477536790186819584 := rfl
  have hBridge57 : ((q11EdgeS001G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082E0AtanValue.lo)) = N3.frac (-339143815258000686781410042359071) (2202592677620498836575651627008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1928858409023 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-270164846529 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.hi) - (1 : Rat)) = N3.frac (-270164846529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12030780987892386007721 : Int) * (-270164846529 : Int) * (11012963388102494182878258135040000 : Int) = (-3250294099217957472943570974050409 : Int) * 5008115926149227645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3250294099217957472943570974050409) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (421242490427 : Int) * (2150969411738768395093409792 : Int) = (303627934697022610957734375 : Int) * 1001623185229845529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082E0AtanValue.hi) = N3.frac (303627934697022610957734375) (2150969411738768395093409792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3250294099217957472943570974050409 : Int) * 2150969411738768395093409792 + (303627934697022610957734375 : Int) * 11012963388102494182878258135040000) * (11012963388102494182878258135040000 : Int) = (-1695719073569201704839970974050409 : Int) * 11012963388102494182878258135040000 * 2150969411738768395093409792 := rfl
  have hBridge77 : ((q11EdgeS001G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082E0AtanValue.hi)) = N3.frac (-1695719073569201704839970974050409) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2202592677620498836575651627008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-169297107066 : Int) * 2202592677620498836575651627008000 ≤ (-339143815258000686781410042359071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1417853121722448335555206949371904 rfl
  have hInt80 : (-339143815258000686781410042359071 : Int) * 1099511627776 < ((-169297107066 : Int)+1) * 2202592677620498836575651627008000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784739555898050501020444677636095 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082E0AtanValue.lo))) = N3.frac (-169297107066) 1099511627776 := root129_rdn_cert (-169297107066 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11012963388102494182878258135040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-169297106793 : Int)-1) * 11012963388102494182878258135040000 < (-1695719073569201704839970974050409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3116362027033450521808697993199615 rfl
  have hInt84 : (-1695719073569201704839970974050409 : Int) * 1099511627776 ≤ (-169297106793 : Int) * 11012963388102494182878258135040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7896601361069043661069560141840384 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082E0AtanValue.hi))) = N3.frac (-169297106793) 1099511627776 := root129_rup_cert (-169297106793 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082E0.g.lo = N3.frac (-84648553533) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-169297107066 : Int) * 549755813888 = (-84648553533 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082E0AtanValue.lo))) = q11EdgeS001G012082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082E0.g.hi = N3.frac (-169297106793) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-169297106793 : Int) * 1099511627776 = (-169297106793 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082E0AtanValue.hi))) = q11EdgeS001G012082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082E0.l.lo = N3.frac (1928858408797) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1928858408797 : Int) * 2199023255552 = (1928858408797 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.lo) = q11EdgeS001G012082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082E0.l.hi = N3.frac (1928858409023) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1928858409023 : Int) * 2199023255552 = (1928858409023 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082E0LogValue.hi) = q11EdgeS001G012082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082E0.a.lo = N3.frac (842484980853) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (842484980853 : Int) * 549755813888 = (842484980853 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G012082E0AtanValue.lo = q11EdgeS001G012082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082E0.a.hi = N3.frac (421242490427) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (421242490427 : Int) * 274877906944 = (421242490427 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G012082E0AtanValue.hi = q11EdgeS001G012082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082E0_exact : edge (q11EdgeS001G012082X) q11EdgeS001G012082Y = q11EdgeS001G012082E0 := by
  rw [q11EdgeS001G012082E0U_exact]
  exact q11EdgeS001G012082E0AtU_exact

end Li2Lean.P0.Q11Data
end
