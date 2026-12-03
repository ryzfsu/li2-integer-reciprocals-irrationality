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
def q11EdgeS001G012082F04U : Rat := ((34567302655563910410221 : Rat) / 5008115926149227645000)
def q11EdgeS001G012082F04LogArgument : Rat := ((1195111216522951596131869519824265616501268841 : Rat) / 25081225129749536167070217430032246025000000)
def q11EdgeS001G012082F04AtanArgument : Rat := ((34567302655563910410221 : Rat) / 461306450850000000000)
theorem q11EdgeS001G012082F04U_exact : q11EdgeS001G012082X + frequencyEdge 4 = q11EdgeS001G012082F04U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 2 + (9 : Int) * 5008115926149227645000) * (5008115926149227645000 : Int) = (34567302655563910410221 : Int) * 5008115926149227645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G012082X + frequencyEdge 4) = N3.frac (34567302655563910410221) (5008115926149227645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082F04U = N3.frac (34567302655563910410221) (5008115926149227645000) := rfl
  have hInt9 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34567302655563910410221 : Int) * 5008115926149227645000 = (34567302655563910410221 : Int) * 5008115926149227645000 := rfl
  have hBridge12 : (q11EdgeS001G012082X + frequencyEdge 4) = q11EdgeS001G012082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082F04LogArgument_exact : q11EdgeS001G012082F04U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082F04LogArgument := by
  have hBridge1 : q11EdgeS001G012082F04U = N3.frac (34567302655563910410221) (5008115926149227645000) := rfl
  have hInt2 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34567302655563910410221 : Int) * (34567302655563910410221 : Int) * (25081225129749536167070217430032246025000000 : Int) = (1194898412881355772666147019824265616501268841 : Int) * 5008115926149227645000 * 5008115926149227645000 := rfl
  have hBridge6 : (q11EdgeS001G012082F04U * q11EdgeS001G012082F04U) = N3.frac (1194898412881355772666147019824265616501268841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04U ^ 2) = (q11EdgeS001G012082F04U * q11EdgeS001G012082F04U) := pow_two q11EdgeS001G012082F04U
  have hBridge8 : (q11EdgeS001G012082F04U ^ 2) = N3.frac (1194898412881355772666147019824265616501268841) (25081225129749536167070217430032246025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1194898412881355772666147019824265616501268841 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 25081225129749536167070217430032246025000000) * (25081225129749536167070217430032246025000000 : Int) = (1195111216522951596131869519824265616501268841 : Int) * 25081225129749536167070217430032246025000000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082F04U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (1195111216522951596131869519824265616501268841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082F04LogArgument = N3.frac (1195111216522951596131869519824265616501268841) (25081225129749536167070217430032246025000000) := rfl
  have hInt23 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1195111216522951596131869519824265616501268841 : Int) * 25081225129749536167070217430032246025000000 = (1195111216522951596131869519824265616501268841 : Int) * 25081225129749536167070217430032246025000000 := rfl
  have hBridge26 : ((q11EdgeS001G012082F04U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082F04AtanArgument_exact : q11EdgeS001G012082F04U / q11EdgeS001G012082Y = q11EdgeS001G012082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G012082F04U = N3.frac (34567302655563910410221) (5008115926149227645000) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34567302655563910410221 : Int) * 1001623185229845529 * (461306450850000000000 : Int) = (34567302655563910410221 : Int) * 5008115926149227645000 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082F04U / q11EdgeS001G012082Y) = N3.frac (34567302655563910410221) (461306450850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082F04AtanArgument = N3.frac (34567302655563910410221) (461306450850000000000) := rfl
  have hInt10 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34567302655563910410221 : Int) * 461306450850000000000 = (34567302655563910410221 : Int) * 461306450850000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082F04U / q11EdgeS001G012082Y) = q11EdgeS001G012082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082F04LogK : Int := 6
def q11EdgeS001G012082F04LogDown : Rat := ((818614491675 : Rat) / 1099511627776)
def q11EdgeS001G012082F04LogUp : Rat := ((204653622919 : Rat) / 274877906944)
def q11EdgeS001G012082F04LogY : Rat := ((-280897136101 : Rat) / 1918126119451)
theorem q11EdgeS001G012082F04LogK_exact : logRed q11EdgeS001G012082F04LogArgument = q11EdgeS001G012082F04LogK := by
  have hBridge1 : q11EdgeS001G012082F04LogArgument = N3.frac (1195111216522951596131869519824265616501268841) (25081225129749536167070217430032246025000000) := rfl
  have hInt2 : (25081225129749536167070217430032246025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6062597367345635277316695385010422678467239 : Int) * 1195111216522951596131869519824265616501268841 + (288880550192232175397914224693340518430088022 : Int) * 25081225129749536167070217430032246025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082F04LogArgument.num = (1195111216522951596131869519824265616501268841 : Int) ∧ q11EdgeS001G012082F04LogArgument.den = (25081225129749536167070217430032246025000000 : Nat) := N3.canonical hInt2 (-6062597367345635277316695385010422678467239) (288880550192232175397914224693340518430088022) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1195111216522951596131869519824265616501268841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1195111216522951596131869519824265616501268841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1195111216522951596131869519824265616501268841 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25081225129749536167070217430032246025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25081225129749536167070217430032246025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25081225129749536167070217430032246025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (802599204151985157346246957761031872800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1195111216522951596131869519824265616501268841 : Int) * 1 * (802599204151985157346246957761031872800000000 : Int) = (1195111216522951596131869519824265616501268841 : Int) * 25081225129749536167070217430032246025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082F04LogArgument / pow2z (5 : Int)) = N3.frac (1195111216522951596131869519824265616501268841) (802599204151985157346246957761031872800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (802599204151985157346246957761031872800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 802599204151985157346246957761031872799999999 rfl
  have hInt41 : (4 : Int) * 802599204151985157346246957761031872800000000 < (1195111216522951596131869519824265616501268841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374936832960914159010620728428669358303806522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G012082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G012082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1195111216522951596131869519824265616501268841 : Int) - (Nat.log2 25081225129749536167070217430032246025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G012082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G012082F04LogDown_exact : rdn (q11EdgeS001G012082F04LogArgument / pow2z q11EdgeS001G012082F04LogK) = q11EdgeS001G012082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G012082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G012082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F04LogArgument = N3.frac (1195111216522951596131869519824265616501268841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1605198408303970314692493915522063745600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195111216522951596131869519824265616501268841 : Int) * 1 * (1605198408303970314692493915522063745600000000 : Int) = (1195111216522951596131869519824265616501268841 : Int) * 25081225129749536167070217430032246025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F04LogArgument / pow2z q11EdgeS001G012082F04LogK) = N3.frac (1195111216522951596131869519824265616501268841) (1605198408303970314692493915522063745600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1605198408303970314692493915522063745600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818614491675 : Int) * 1605198408303970314692493915522063745600000000 ≤ (1195111216522951596131869519824265616501268841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1232338280723510298893184111807751457298927616 rfl
  have hInt18 : (1195111216522951596131869519824265616501268841 : Int) * 1099511627776 < ((818614491675 : Int)+1) * 1605198408303970314692493915522063745600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372860127580460015799309803714312288301072383 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082F04LogArgument / pow2z q11EdgeS001G012082F04LogK)) = N3.frac (818614491675) 1099511627776 := root129_rdn_cert (818614491675 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082F04LogDown = N3.frac (818614491675) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818614491675 : Int) * 1099511627776 = (818614491675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082F04LogArgument / pow2z q11EdgeS001G012082F04LogK)) = q11EdgeS001G012082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082F04LogUp_exact : rup (q11EdgeS001G012082F04LogArgument / pow2z q11EdgeS001G012082F04LogK) = q11EdgeS001G012082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G012082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G012082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F04LogArgument = N3.frac (1195111216522951596131869519824265616501268841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1605198408303970314692493915522063745600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1195111216522951596131869519824265616501268841 : Int) * 1 * (1605198408303970314692493915522063745600000000 : Int) = (1195111216522951596131869519824265616501268841 : Int) * 25081225129749536167070217430032246025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F04LogArgument / pow2z q11EdgeS001G012082F04LogK) = N3.frac (1195111216522951596131869519824265616501268841) (1605198408303970314692493915522063745600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1605198408303970314692493915522063745600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818614491676 : Int)-1) * 1605198408303970314692493915522063745600000000 < (1195111216522951596131869519824265616501268841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1232338280723510298893184111807751457298927615 rfl
  have hInt18 : (1195111216522951596131869519824265616501268841 : Int) * 1099511627776 ≤ (818614491676 : Int) * 1605198408303970314692493915522063745600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372860127580460015799309803714312288301072384 rfl
  have hBridge19 : (rup (q11EdgeS001G012082F04LogArgument / pow2z q11EdgeS001G012082F04LogK)) = N3.frac (818614491676) 1099511627776 := root129_rup_cert (818614491676 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082F04LogUp = N3.frac (204653622919) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818614491676 : Int) * 274877906944 = (204653622919 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082F04LogArgument / pow2z q11EdgeS001G012082F04LogK)) = q11EdgeS001G012082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082F04LogY_exact : logCoordinate q11EdgeS001G012082F04LogDown = q11EdgeS001G012082F04LogY := by
  have hBridge1 : q11EdgeS001G012082F04LogDown = N3.frac (818614491675) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818614491675 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280897136101 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082F04LogDown - (1 : Rat)) = N3.frac (-280897136101) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818614491675 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918126119451 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082F04LogDown + (1 : Rat)) = N3.frac (1918126119451) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280897136101 : Int) * 1099511627776 * (1918126119451 : Int) = (-280897136101 : Int) * 1099511627776 * (1918126119451 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082F04LogDown - (1 : Rat)) / (q11EdgeS001G012082F04LogDown + (1 : Rat))) = N3.frac (-280897136101) (1918126119451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082F04LogDown = ((q11EdgeS001G012082F04LogDown - (1 : Rat)) / (q11EdgeS001G012082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082F04LogDown = N3.frac (-280897136101) (1918126119451) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt23 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280897136101 : Int) * 1918126119451 = (-280897136101 : Int) * 1918126119451 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082F04LogDown = q11EdgeS001G012082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082F04LogH0 : Rat := ((2352928072948166947855073861751251358845065063800362678887592274365992518378108303512052829859659744599427682731463983704215308 : Rat) / 2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465)
def q11EdgeS001G012082F04LogH1 : Rat := ((214406428316258023201133269476871912678980604285325094500113659292341108270055470782298315905161882243 : Rat) / 634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465)
def q11EdgeS001G012082F04LogH2 : Rat := ((35051743543019954795816907262300816489509474914336590785518169610243448699488 : Rat) / 172570355742471482282177603993134933538875457290982073720361873572029602056465)
def q11EdgeS001G012082F04LogH3 : Rat := ((1362865859017308264069501654055027531935658497891839 : Rat) / 9380843086264042841147201358151731147724057844661093)
def q11EdgeS001G012082F04LogH4 : Rat := ((41181414720949364583295220 : Rat) / 364241573201895040133598699)
def q11EdgeS001G012082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082F04LogP1 : Rat := ((78903201069743717482201 : Rat) / 3679207810120151920541401)
def q11EdgeS001G012082F04LogP2 : Rat := ((6225715139052406122834824979039069394751804401 : Rat) / 13536570110049123868899280459093407139572955042801)
def q11EdgeS001G012082F04LogP3 : Rat := ((491228853419599467626399611687209035226757195293337033601413350966601 : Rat) / 49803854471131740918377374889793631612951069925247351723048159761047504201)
def q11EdgeS001G012082F04LogP4 : Rat := ((38759528992626320505620873338548362770853022186308294574625847900160137479272415845362968801 : Rat) / 183238730344275349490861530080637419261151396001604102507711794392012097355293605393749095741925601)
def q11EdgeS001G012082F04LogP5 : Rat := ((3058250909473755724550334222695745989476985899648810919213617899487149728727636127542846434529980852386642235811001 : Rat) / 674173367799158340005689841198350176506900909756764087540093502099047959808699737163834988606165038743581149641078182307001)
def q11EdgeS001G012082F04LogP6 : Rat := ((241305786431934339579117540769864154069649301226235251839596000993133075346584128193984958836371475163620668208348857590541991981017493201 : Rat) / 2480423920181669100894502692610158298300965706327462652673070298601280792307752983591153710243183399538782633036515566110518329348935568571112648401)
theorem q11EdgeS001G012082F04LogH6_exact : hsum (q11EdgeS001G012082F04LogY ^ 2) 6 0 = q11EdgeS001G012082F04LogH6 := by
  have hBridge1 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt2 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge6 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge8 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082F04LogH5_exact : hsum (q11EdgeS001G012082F04LogY ^ 2) 5 1 = q11EdgeS001G012082F04LogH5 := by
  have hBridge1 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt2 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge6 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge8 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78903201069743717482201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3679207810120151920541401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH6)) = q11EdgeS001G012082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F04LogY ^ 2) 5 0 q11EdgeS001G012082F04LogH6 q11EdgeS001G012082F04LogH5 q11EdgeS001G012082F04LogH6_exact hBridge32
theorem q11EdgeS001G012082F04LogH4_exact : hsum (q11EdgeS001G012082F04LogY ^ 2) 4 2 = q11EdgeS001G012082F04LogH4 := by
  have hBridge1 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt2 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge6 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge8 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F04LogH4 = N3.frac (41181414720949364583295220) (364241573201895040133598699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40471285911321671125955411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78903201069743717482201 : Int) * (1 : Int) * (40471285911321671125955411 : Int) = (78903201069743717482201 : Int) * 3679207810120151920541401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH5) = N3.frac (78903201069743717482201) (40471285911321671125955411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40471285911321671125955411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364241573201895040133598699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40471285911321671125955411 + (78903201069743717482201 : Int) * 9) * (364241573201895040133598699 : Int) = (41181414720949364583295220 : Int) * 9 * 40471285911321671125955411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH5)) = N3.frac (41181414720949364583295220) (364241573201895040133598699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364241573201895040133598699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364241573201895040133598699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41181414720949364583295220 : Int) * 364241573201895040133598699 = (41181414720949364583295220 : Int) * 364241573201895040133598699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH5)) = q11EdgeS001G012082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F04LogY ^ 2) 4 1 q11EdgeS001G012082F04LogH5 q11EdgeS001G012082F04LogH4 q11EdgeS001G012082F04LogH5_exact hBridge32
theorem q11EdgeS001G012082F04LogH3_exact : hsum (q11EdgeS001G012082F04LogY ^ 2) 3 3 = q11EdgeS001G012082F04LogH3 := by
  have hBridge1 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt2 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge6 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge8 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F04LogH3 = N3.frac (1362865859017308264069501654055027531935658497891839) (9380843086264042841147201358151731147724057844661093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F04LogH4 = N3.frac (41181414720949364583295220) (364241573201895040133598699) := rfl
  have hInt19 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364241573201895040133598699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1340120440894863263021028765450247306817722549237299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78903201069743717482201 : Int) * (41181414720949364583295220 : Int) * (1340120440894863263021028765450247306817722549237299 : Int) = (3249345446063571578353269800682889302562278379220 : Int) * 3679207810120151920541401 * 364241573201895040133598699 := rfl
  have hBridge23 : ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH4) = N3.frac (3249345446063571578353269800682889302562278379220) (1340120440894863263021028765450247306817722549237299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1340120440894863263021028765450247306817722549237299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9380843086264042841147201358151731147724057844661093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1340120440894863263021028765450247306817722549237299 + (3249345446063571578353269800682889302562278379220 : Int) * 7) * (9380843086264042841147201358151731147724057844661093 : Int) = (1362865859017308264069501654055027531935658497891839 : Int) * 7 * 1340120440894863263021028765450247306817722549237299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH4)) = N3.frac (1362865859017308264069501654055027531935658497891839) (9380843086264042841147201358151731147724057844661093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9380843086264042841147201358151731147724057844661093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9380843086264042841147201358151731147724057844661093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1362865859017308264069501654055027531935658497891839 : Int) * 9380843086264042841147201358151731147724057844661093 = (1362865859017308264069501654055027531935658497891839 : Int) * 9380843086264042841147201358151731147724057844661093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH4)) = q11EdgeS001G012082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F04LogY ^ 2) 3 2 q11EdgeS001G012082F04LogH4 q11EdgeS001G012082F04LogH3 q11EdgeS001G012082F04LogH4_exact hBridge32
theorem q11EdgeS001G012082F04LogH2_exact : hsum (q11EdgeS001G012082F04LogY ^ 2) 2 4 = q11EdgeS001G012082F04LogH2 := by
  have hBridge1 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt2 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge6 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge8 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F04LogH2 = N3.frac (35051743543019954795816907262300816489509474914336590785518169610243448699488) (172570355742471482282177603993134933538875457290982073720361873572029602056465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F04LogH3 = N3.frac (1362865859017308264069501654055027531935658497891839) (9380843086264042841147201358151731147724057844661093) := rfl
  have hInt19 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9380843086264042841147201358151731147724057844661093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34514071148494296456435520798626986707775091458196414744072374714405920411293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78903201069743717482201 : Int) * (1362865859017308264069501654055027531935658497891839 : Int) * (34514071148494296456435520798626986707775091458196414744072374714405920411293 : Int) = (107534478905131667876277292734765956346876691228035208289158979167505657639 : Int) * 3679207810120151920541401 * 9380843086264042841147201358151731147724057844661093 := rfl
  have hBridge23 : ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH3) = N3.frac (107534478905131667876277292734765956346876691228035208289158979167505657639) (34514071148494296456435520798626986707775091458196414744072374714405920411293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34514071148494296456435520798626986707775091458196414744072374714405920411293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172570355742471482282177603993134933538875457290982073720361873572029602056465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34514071148494296456435520798626986707775091458196414744072374714405920411293 + (107534478905131667876277292734765956346876691228035208289158979167505657639 : Int) * 5) * (172570355742471482282177603993134933538875457290982073720361873572029602056465 : Int) = (35051743543019954795816907262300816489509474914336590785518169610243448699488 : Int) * 5 * 34514071148494296456435520798626986707775091458196414744072374714405920411293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH3)) = N3.frac (35051743543019954795816907262300816489509474914336590785518169610243448699488) (172570355742471482282177603993134933538875457290982073720361873572029602056465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172570355742471482282177603993134933538875457290982073720361873572029602056465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172570355742471482282177603993134933538875457290982073720361873572029602056465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35051743543019954795816907262300816489509474914336590785518169610243448699488 : Int) * 172570355742471482282177603993134933538875457290982073720361873572029602056465 = (35051743543019954795816907262300816489509474914336590785518169610243448699488 : Int) * 172570355742471482282177603993134933538875457290982073720361873572029602056465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH3)) = q11EdgeS001G012082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F04LogY ^ 2) 2 3 q11EdgeS001G012082F04LogH3 q11EdgeS001G012082F04LogH2 q11EdgeS001G012082F04LogH3_exact hBridge32
theorem q11EdgeS001G012082F04LogH1_exact : hsum (q11EdgeS001G012082F04LogY ^ 2) 1 5 = q11EdgeS001G012082F04LogH1 := by
  have hBridge1 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt2 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge6 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge8 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F04LogH1 = N3.frac (214406428316258023201133269476871912678980604285325094500113659292341108270055470782298315905161882243) (634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F04LogH2 = N3.frac (35051743543019954795816907262300816489509474914336590785518169610243448699488) (172570355742471482282177603993134933538875457290982073720361873572029602056465) := rfl
  have hInt19 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172570355742471482282177603993134933538875457290982073720361873572029602056465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78903201069743717482201 : Int) * (35051743543019954795816907262300816489509474914336590785518169610243448699488 : Int) * (634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465 : Int) = (2765694768619994539188202233735693432350741903472356103706536769567135824691356552518110323237813088 : Int) * 3679207810120151920541401 * 172570355742471482282177603993134933538875457290982073720361873572029602056465 := rfl
  have hBridge23 : ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH2) = N3.frac (2765694768619994539188202233735693432350741903472356103706536769567135824691356552518110323237813088) (634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465 + (2765694768619994539188202233735693432350741903472356103706536769567135824691356552518110323237813088 : Int) * 3) * (634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465 : Int) = (214406428316258023201133269476871912678980604285325094500113659292341108270055470782298315905161882243 : Int) * 3 * 634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH2)) = N3.frac (214406428316258023201133269476871912678980604285325094500113659292341108270055470782298315905161882243) (634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214406428316258023201133269476871912678980604285325094500113659292341108270055470782298315905161882243 : Int) * 634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465 = (214406428316258023201133269476871912678980604285325094500113659292341108270055470782298315905161882243 : Int) * 634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH2)) = q11EdgeS001G012082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F04LogY ^ 2) 1 4 q11EdgeS001G012082F04LogH2 q11EdgeS001G012082F04LogH1 q11EdgeS001G012082F04LogH2_exact hBridge32
theorem q11EdgeS001G012082F04LogH0_exact : hsum (q11EdgeS001G012082F04LogY ^ 2) 0 6 = q11EdgeS001G012082F04LogH0 := by
  have hBridge1 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt2 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge6 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge8 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F04LogH0 = N3.frac (2352928072948166947855073861751251358845065063800362678887592274365992518378108303512052829859659744599427682731463983704215308) (2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F04LogH1 = N3.frac (214406428316258023201133269476871912678980604285325094500113659292341108270055470782298315905161882243) (634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465) := rfl
  have hInt19 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78903201069743717482201 : Int) * (214406428316258023201133269476871912678980604285325094500113659292341108270055470782298315905161882243 : Int) * (2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465 : Int) = (16917353524083299735358561998967997248653411493175115561168289592791337640963714239364594339297885352918999225128082010456843 : Int) * 3679207810120151920541401 * 634922200642914085985835201729408657739889587145558215189221367568321917336092342689340616745772207465 := rfl
  have hBridge23 : ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH1) = N3.frac (16917353524083299735358561998967997248653411493175115561168289592791337640963714239364594339297885352918999225128082010456843) (2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465 + (16917353524083299735358561998967997248653411493175115561168289592791337640963714239364594339297885352918999225128082010456843 : Int) * 1) * (2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465 : Int) = (2352928072948166947855073861751251358845065063800362678887592274365992518378108303512052829859659744599427682731463983704215308 : Int) * 1 * 2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH1)) = N3.frac (2352928072948166947855073861751251358845065063800362678887592274365992518378108303512052829859659744599427682731463983704215308) (2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2352928072948166947855073861751251358845065063800362678887592274365992518378108303512052829859659744599427682731463983704215308 : Int) * 2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465 = (2352928072948166947855073861751251358845065063800362678887592274365992518378108303512052829859659744599427682731463983704215308 : Int) * 2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082F04LogY ^ 2) * q11EdgeS001G012082F04LogH1)) = q11EdgeS001G012082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F04LogY ^ 2) 0 5 q11EdgeS001G012082F04LogH1 q11EdgeS001G012082F04LogH0 q11EdgeS001G012082F04LogH1_exact hBridge32
theorem q11EdgeS001G012082F04LogP0_exact : (q11EdgeS001G012082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082F04LogP0 := by
  have hBridge1 : q11EdgeS001G012082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082F04LogP1_exact : (q11EdgeS001G012082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082F04LogP1 := by
  have hBridge1 : q11EdgeS001G012082F04LogP1 = N3.frac (78903201069743717482201) (3679207810120151920541401) := rfl
  have hBridge2 : q11EdgeS001G012082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt4 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge8 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge10 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78903201069743717482201 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1 * 3679207810120151920541401 := rfl
  have hBridge15 : (q11EdgeS001G012082F04LogP0 * (q11EdgeS001G012082F04LogY ^ 2)) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78903201069743717482201 : Int) * 3679207810120151920541401 = (78903201069743717482201 : Int) * 3679207810120151920541401 := rfl
  have hBridge19 : (q11EdgeS001G012082F04LogP0 * (q11EdgeS001G012082F04LogY ^ 2)) = q11EdgeS001G012082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F04LogY ^ 2) 0 q11EdgeS001G012082F04LogP0 q11EdgeS001G012082F04LogP1 q11EdgeS001G012082F04LogP0_exact hBridge19
theorem q11EdgeS001G012082F04LogP2_exact : (q11EdgeS001G012082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082F04LogP2 := by
  have hBridge1 : q11EdgeS001G012082F04LogP2 = N3.frac (6225715139052406122834824979039069394751804401) (13536570110049123868899280459093407139572955042801) := rfl
  have hBridge2 : q11EdgeS001G012082F04LogP1 = N3.frac (78903201069743717482201) (3679207810120151920541401) := rfl
  have hBridge3 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt4 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge8 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge10 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge9.trans hBridge8
  have hInt11 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13536570110049123868899280459093407139572955042801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78903201069743717482201 : Int) * (78903201069743717482201 : Int) * (13536570110049123868899280459093407139572955042801 : Int) = (6225715139052406122834824979039069394751804401 : Int) * 3679207810120151920541401 * 3679207810120151920541401 := rfl
  have hBridge15 : (q11EdgeS001G012082F04LogP1 * (q11EdgeS001G012082F04LogY ^ 2)) = N3.frac (6225715139052406122834824979039069394751804401) (13536570110049123868899280459093407139572955042801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13536570110049123868899280459093407139572955042801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13536570110049123868899280459093407139572955042801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6225715139052406122834824979039069394751804401 : Int) * 13536570110049123868899280459093407139572955042801 = (6225715139052406122834824979039069394751804401 : Int) * 13536570110049123868899280459093407139572955042801 := rfl
  have hBridge19 : (q11EdgeS001G012082F04LogP1 * (q11EdgeS001G012082F04LogY ^ 2)) = q11EdgeS001G012082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F04LogY ^ 2) 1 q11EdgeS001G012082F04LogP1 q11EdgeS001G012082F04LogP2 q11EdgeS001G012082F04LogP1_exact hBridge19
theorem q11EdgeS001G012082F04LogP3_exact : (q11EdgeS001G012082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082F04LogP3 := by
  have hBridge1 : q11EdgeS001G012082F04LogP3 = N3.frac (491228853419599467626399611687209035226757195293337033601413350966601) (49803854471131740918377374889793631612951069925247351723048159761047504201) := rfl
  have hBridge2 : q11EdgeS001G012082F04LogP2 = N3.frac (6225715139052406122834824979039069394751804401) (13536570110049123868899280459093407139572955042801) := rfl
  have hBridge3 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt4 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge8 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge10 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge9.trans hBridge8
  have hInt11 : (13536570110049123868899280459093407139572955042801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49803854471131740918377374889793631612951069925247351723048159761047504201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6225715139052406122834824979039069394751804401 : Int) * (78903201069743717482201 : Int) * (49803854471131740918377374889793631612951069925247351723048159761047504201 : Int) = (491228853419599467626399611687209035226757195293337033601413350966601 : Int) * 13536570110049123868899280459093407139572955042801 * 3679207810120151920541401 := rfl
  have hBridge15 : (q11EdgeS001G012082F04LogP2 * (q11EdgeS001G012082F04LogY ^ 2)) = N3.frac (491228853419599467626399611687209035226757195293337033601413350966601) (49803854471131740918377374889793631612951069925247351723048159761047504201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49803854471131740918377374889793631612951069925247351723048159761047504201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49803854471131740918377374889793631612951069925247351723048159761047504201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (491228853419599467626399611687209035226757195293337033601413350966601 : Int) * 49803854471131740918377374889793631612951069925247351723048159761047504201 = (491228853419599467626399611687209035226757195293337033601413350966601 : Int) * 49803854471131740918377374889793631612951069925247351723048159761047504201 := rfl
  have hBridge19 : (q11EdgeS001G012082F04LogP2 * (q11EdgeS001G012082F04LogY ^ 2)) = q11EdgeS001G012082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F04LogY ^ 2) 2 q11EdgeS001G012082F04LogP2 q11EdgeS001G012082F04LogP3 q11EdgeS001G012082F04LogP2_exact hBridge19
theorem q11EdgeS001G012082F04LogP4_exact : (q11EdgeS001G012082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082F04LogP4 := by
  have hBridge1 : q11EdgeS001G012082F04LogP4 = N3.frac (38759528992626320505620873338548362770853022186308294574625847900160137479272415845362968801) (183238730344275349490861530080637419261151396001604102507711794392012097355293605393749095741925601) := rfl
  have hBridge2 : q11EdgeS001G012082F04LogP3 = N3.frac (491228853419599467626399611687209035226757195293337033601413350966601) (49803854471131740918377374889793631612951069925247351723048159761047504201) := rfl
  have hBridge3 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt4 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge8 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge10 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge9.trans hBridge8
  have hInt11 : (49803854471131740918377374889793631612951069925247351723048159761047504201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183238730344275349490861530080637419261151396001604102507711794392012097355293605393749095741925601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (491228853419599467626399611687209035226757195293337033601413350966601 : Int) * (78903201069743717482201 : Int) * (183238730344275349490861530080637419261151396001604102507711794392012097355293605393749095741925601 : Int) = (38759528992626320505620873338548362770853022186308294574625847900160137479272415845362968801 : Int) * 49803854471131740918377374889793631612951069925247351723048159761047504201 * 3679207810120151920541401 := rfl
  have hBridge15 : (q11EdgeS001G012082F04LogP3 * (q11EdgeS001G012082F04LogY ^ 2)) = N3.frac (38759528992626320505620873338548362770853022186308294574625847900160137479272415845362968801) (183238730344275349490861530080637419261151396001604102507711794392012097355293605393749095741925601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183238730344275349490861530080637419261151396001604102507711794392012097355293605393749095741925601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183238730344275349490861530080637419261151396001604102507711794392012097355293605393749095741925601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38759528992626320505620873338548362770853022186308294574625847900160137479272415845362968801 : Int) * 183238730344275349490861530080637419261151396001604102507711794392012097355293605393749095741925601 = (38759528992626320505620873338548362770853022186308294574625847900160137479272415845362968801 : Int) * 183238730344275349490861530080637419261151396001604102507711794392012097355293605393749095741925601 := rfl
  have hBridge19 : (q11EdgeS001G012082F04LogP3 * (q11EdgeS001G012082F04LogY ^ 2)) = q11EdgeS001G012082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F04LogY ^ 2) 3 q11EdgeS001G012082F04LogP3 q11EdgeS001G012082F04LogP4 q11EdgeS001G012082F04LogP3_exact hBridge19
theorem q11EdgeS001G012082F04LogP5_exact : (q11EdgeS001G012082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082F04LogP5 := by
  have hBridge1 : q11EdgeS001G012082F04LogP5 = N3.frac (3058250909473755724550334222695745989476985899648810919213617899487149728727636127542846434529980852386642235811001) (674173367799158340005689841198350176506900909756764087540093502099047959808699737163834988606165038743581149641078182307001) := rfl
  have hBridge2 : q11EdgeS001G012082F04LogP4 = N3.frac (38759528992626320505620873338548362770853022186308294574625847900160137479272415845362968801) (183238730344275349490861530080637419261151396001604102507711794392012097355293605393749095741925601) := rfl
  have hBridge3 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt4 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge8 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge10 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge9.trans hBridge8
  have hInt11 : (183238730344275349490861530080637419261151396001604102507711794392012097355293605393749095741925601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (674173367799158340005689841198350176506900909756764087540093502099047959808699737163834988606165038743581149641078182307001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38759528992626320505620873338548362770853022186308294574625847900160137479272415845362968801 : Int) * (78903201069743717482201 : Int) * (674173367799158340005689841198350176506900909756764087540093502099047959808699737163834988606165038743581149641078182307001 : Int) = (3058250909473755724550334222695745989476985899648810919213617899487149728727636127542846434529980852386642235811001 : Int) * 183238730344275349490861530080637419261151396001604102507711794392012097355293605393749095741925601 * 3679207810120151920541401 := rfl
  have hBridge15 : (q11EdgeS001G012082F04LogP4 * (q11EdgeS001G012082F04LogY ^ 2)) = N3.frac (3058250909473755724550334222695745989476985899648810919213617899487149728727636127542846434529980852386642235811001) (674173367799158340005689841198350176506900909756764087540093502099047959808699737163834988606165038743581149641078182307001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (674173367799158340005689841198350176506900909756764087540093502099047959808699737163834988606165038743581149641078182307001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (674173367799158340005689841198350176506900909756764087540093502099047959808699737163834988606165038743581149641078182307001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3058250909473755724550334222695745989476985899648810919213617899487149728727636127542846434529980852386642235811001 : Int) * 674173367799158340005689841198350176506900909756764087540093502099047959808699737163834988606165038743581149641078182307001 = (3058250909473755724550334222695745989476985899648810919213617899487149728727636127542846434529980852386642235811001 : Int) * 674173367799158340005689841198350176506900909756764087540093502099047959808699737163834988606165038743581149641078182307001 := rfl
  have hBridge19 : (q11EdgeS001G012082F04LogP4 * (q11EdgeS001G012082F04LogY ^ 2)) = q11EdgeS001G012082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F04LogY ^ 2) 4 q11EdgeS001G012082F04LogP4 q11EdgeS001G012082F04LogP5 q11EdgeS001G012082F04LogP4_exact hBridge19
theorem q11EdgeS001G012082F04LogP6_exact : (q11EdgeS001G012082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082F04LogP6 := by
  have hBridge1 : q11EdgeS001G012082F04LogP6 = N3.frac (241305786431934339579117540769864154069649301226235251839596000993133075346584128193984958836371475163620668208348857590541991981017493201) (2480423920181669100894502692610158298300965706327462652673070298601280792307752983591153710243183399538782633036515566110518329348935568571112648401) := rfl
  have hBridge2 : q11EdgeS001G012082F04LogP5 = N3.frac (3058250909473755724550334222695745989476985899648810919213617899487149728727636127542846434529980852386642235811001) (674173367799158340005689841198350176506900909756764087540093502099047959808699737163834988606165038743581149641078182307001) := rfl
  have hBridge3 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hInt4 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge8 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge10 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge9.trans hBridge8
  have hInt11 : (674173367799158340005689841198350176506900909756764087540093502099047959808699737163834988606165038743581149641078182307001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2480423920181669100894502692610158298300965706327462652673070298601280792307752983591153710243183399538782633036515566110518329348935568571112648401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3058250909473755724550334222695745989476985899648810919213617899487149728727636127542846434529980852386642235811001 : Int) * (78903201069743717482201 : Int) * (2480423920181669100894502692610158298300965706327462652673070298601280792307752983591153710243183399538782633036515566110518329348935568571112648401 : Int) = (241305786431934339579117540769864154069649301226235251839596000993133075346584128193984958836371475163620668208348857590541991981017493201 : Int) * 674173367799158340005689841198350176506900909756764087540093502099047959808699737163834988606165038743581149641078182307001 * 3679207810120151920541401 := rfl
  have hBridge15 : (q11EdgeS001G012082F04LogP5 * (q11EdgeS001G012082F04LogY ^ 2)) = N3.frac (241305786431934339579117540769864154069649301226235251839596000993133075346584128193984958836371475163620668208348857590541991981017493201) (2480423920181669100894502692610158298300965706327462652673070298601280792307752983591153710243183399538782633036515566110518329348935568571112648401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2480423920181669100894502692610158298300965706327462652673070298601280792307752983591153710243183399538782633036515566110518329348935568571112648401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2480423920181669100894502692610158298300965706327462652673070298601280792307752983591153710243183399538782633036515566110518329348935568571112648401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241305786431934339579117540769864154069649301226235251839596000993133075346584128193984958836371475163620668208348857590541991981017493201 : Int) * 2480423920181669100894502692610158298300965706327462652673070298601280792307752983591153710243183399538782633036515566110518329348935568571112648401 = (241305786431934339579117540769864154069649301226235251839596000993133075346584128193984958836371475163620668208348857590541991981017493201 : Int) * 2480423920181669100894502692610158298300965706327462652673070298601280792307752983591153710243183399538782633036515566110518329348935568571112648401 := rfl
  have hBridge19 : (q11EdgeS001G012082F04LogP5 * (q11EdgeS001G012082F04LogY ^ 2)) = q11EdgeS001G012082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F04LogY ^ 2) 5 q11EdgeS001G012082F04LogP5 q11EdgeS001G012082F04LogP6 q11EdgeS001G012082F04LogP5_exact hBridge19
def q11EdgeS001G012082F04LogPositive : QI := ⟨((2124187726025 : Rat) / 549755813888), ((1062093863029 : Rat) / 274877906944)⟩
theorem q11EdgeS001G012082F04LogPositive_exact : logPos q11EdgeS001G012082F04LogArgument q11EdgeS001G012082F04LogK = q11EdgeS001G012082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082F04LogArgument q11EdgeS001G012082F04LogK q11EdgeS001G012082F04LogDown q11EdgeS001G012082F04LogUp q11EdgeS001G012082F04LogY q11EdgeS001G012082F04LogH0 q11EdgeS001G012082F04LogP6 q11EdgeS001G012082F04LogPositive
    q11EdgeS001G012082F04LogDown_exact q11EdgeS001G012082F04LogUp_exact q11EdgeS001G012082F04LogY_exact q11EdgeS001G012082F04LogH0_exact q11EdgeS001G012082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F04LogDown = N3.frac (818614491675) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082F04LogUp = N3.frac (204653622919) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G012082F04LogY = N3.frac (-280897136101) (1918126119451) := rfl
  have hBridge7 : q11EdgeS001G012082F04LogH0 = N3.frac (2352928072948166947855073861751251358845065063800362678887592274365992518378108303512052829859659744599427682731463983704215308) (2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465) := rfl
  have hBridge8 : q11EdgeS001G012082F04LogP6 = N3.frac (241305786431934339579117540769864154069649301226235251839596000993133075346584128193984958836371475163620668208348857590541991981017493201) (2480423920181669100894502692610158298300965706327462652673070298601280792307752983591153710243183399538782633036515566110518329348935568571112648401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818614491675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818614491674 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918126119451 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918126119450 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280897136101 : Int) * 1 < (0 : Int) * 1918126119451 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280897136100 rfl
  have hBridge16 : q11EdgeS001G012082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G012082F04LogY) = N3.frac (280897136101) (1918126119451) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280897136101) (1918126119451))
  have hInt18 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280897136101 : Int) * (2352928072948166947855073861751251358845065063800362678887592274365992518378108303512052829859659744599427682731463983704215308 : Int) * (4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715 : Int) = (-660930757142784907470116452567748911152563431398530723704648966372780333920803231910543320042991040008296337522927086065542613498683634108 : Int) * 1918126119451 * 2336010719424083648119715299752283361596411652307187563326423984773201180737144589272688235520361859246508683506335901693758465 := rfl
  have hBridge22 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogH0) = N3.frac (-660930757142784907470116452567748911152563431398530723704648966372780333920803231910543320042991040008296337522927086065542613498683634108) (4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-660930757142784907470116452567748911152563431398530723704648966372780333920803231910543320042991040008296337522927086065542613498683634108 : Int) * (4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715 : Int) = (-1321861514285569814940232905135497822305126862797061447409297932745560667841606463821086640085982080016592675045854172131085226997367268216 : Int) * 1 * 4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogH0)) = N3.frac (-1321861514285569814940232905135497822305126862797061447409297932745560667841606463821086640085982080016592675045854172131085226997367268216) (4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2480423920181669100894502692610158298300965706327462652673070298601280792307752983591153710243183399538782633036515566110518329348935568571112648401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4757765908611501915442924642714793631062857036763725214642926964025800559247692921357166944560818243682227235082923755606124968468281345460736621214793490147851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280897136101 : Int) * (241305786431934339579117540769864154069649301226235251839596000993133075346584128193984958836371475163620668208348857590541991981017493201 : Int) * (4757765908611501915442924642714793631062857036763725214642926964025800559247692921357166944560818243682227235082923755606124968468281345460736621214793490147851 : Int) = (67782104333329899357450930907108947604983512799885349727831008511823432632034129602752224311807120848029696081657132875098340851847521396143139149301 : Int) * 1918126119451 * 2480423920181669100894502692610158298300965706327462652673070298601280792307752983591153710243183399538782633036515566110518329348935568571112648401 := rfl
  have hBridge32 : ((-q11EdgeS001G012082F04LogY) * q11EdgeS001G012082F04LogP6) = N3.frac (67782104333329899357450930907108947604983512799885349727831008511823432632034129602752224311807120848029696081657132875098340851847521396143139149301) (4757765908611501915442924642714793631062857036763725214642926964025800559247692921357166944560818243682227235082923755606124968468281345460736621214793490147851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918126119451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280897136101 : Int) * (-280897136101 : Int) * (3679207810120151920541401 : Int) = (78903201069743717482201 : Int) * 1918126119451 * 1918126119451 := rfl
  have hBridge37 : (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) = N3.frac (78903201069743717482201) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G012082F04LogY ^ 2) = (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogY) := pow_two q11EdgeS001G012082F04LogY
  have hBridge39 : (q11EdgeS001G012082F04LogY ^ 2) = N3.frac (78903201069743717482201) (3679207810120151920541401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3679207810120151920541401 - (78903201069743717482201 : Int) * 1) * (3679207810120151920541401 : Int) = (3600304609050408203059200 : Int) * 1 * 3679207810120151920541401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G012082F04LogY ^ 2)) = N3.frac (3600304609050408203059200) (3679207810120151920541401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4757765908611501915442924642714793631062857036763725214642926964025800559247692921357166944560818243682227235082923755606124968468281345460736621214793490147851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3679207810120151920541401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4655732269984906993564371291406831676251303178473520136598835332534550176864101407612847491577235025049555909566210573740306536497350672229228919744898478899200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3600304609050408203059200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (67782104333329899357450930907108947604983512799885349727831008511823432632034129602752224311807120848029696081657132875098340851847521396143139149301 : Int) * 3679207810120151920541401 * (4655732269984906993564371291406831676251303178473520136598835332534550176864101407612847491577235025049555909566210573740306536497350672229228919744898478899200 : Int) = (67782104333329899357450930907108947604983512799885349727831008511823432632034129602752224311807120848029696081657132875098340851847521396143139149301 : Int) * 4757765908611501915442924642714793631062857036763725214642926964025800559247692921357166944560818243682227235082923755606124968468281345460736621214793490147851 * (3600304609050408203059200 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G012082F04LogY) * q11EdgeS001G012082F04LogP6) / ((1 : Rat) - (q11EdgeS001G012082F04LogY ^ 2))) = N3.frac (67782104333329899357450930907108947604983512799885349727831008511823432632034129602752224311807120848029696081657132875098340851847521396143139149301) (4655732269984906993564371291406831676251303178473520136598835332534550176864101407612847491577235025049555909566210573740306536497350672229228919744898478899200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4655732269984906993564371291406831676251303178473520136598835332534550176864101407612847491577235025049555909566210573740306536497350672229228919744898478899200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2327866134992453496782185645703415838125651589236760068299417666267275088432050703806423745788617512524777954783105286870153268248675336114614459872449239449600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (67782104333329899357450930907108947604983512799885349727831008511823432632034129602752224311807120848029696081657132875098340851847521396143139149301 : Int) * (2327866134992453496782185645703415838125651589236760068299417666267275088432050703806423745788617512524777954783105286870153268248675336114614459872449239449600 : Int) = (67782104333329899357450930907108947604983512799885349727831008511823432632034129602752224311807120848029696081657132875098340851847521396143139149301 : Int) * 1 * 4655732269984906993564371291406831676251303178473520136598835332534550176864101407612847491577235025049555909566210573740306536497350672229228919744898478899200 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G012082F04LogY) * q11EdgeS001G012082F04LogP6) / ((1 : Rat) - (q11EdgeS001G012082F04LogY ^ 2)))) = N3.frac (67782104333329899357450930907108947604983512799885349727831008511823432632034129602752224311807120848029696081657132875098340851847521396143139149301) (2327866134992453496782185645703415838125651589236760068299417666267275088432050703806423745788617512524777954783105286870153268248675336114614459872449239449600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G012082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G012082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G012082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G012082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204653622919 : Int) * 1099511627776 - (818614491675 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G012082F04LogUp - q11EdgeS001G012082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818614491675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818614491675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818614491675 : Int) = (1 : Int) * 1099511627776 * (818614491675 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G012082F04LogUp - q11EdgeS001G012082F04LogDown) / q11EdgeS001G012082F04LogDown) = N3.frac (1) (818614491675) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2327866134992453496782185645703415838125651589236760068299417666267275088432050703806423745788617512524777954783105286870153268248675336114614459872449239449600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1321861514285569814940232905135497822305126862797061447409297932745560667841606463821086640085982080016592675045854172131085226997367268216 : Int) * 2327866134992453496782185645703415838125651589236760068299417666267275088432050703806423745788617512524777954783105286870153268248675336114614459872449239449600 - (67782104333329899357450930907108947604983512799885349727831008511823432632034129602752224311807120848029696081657132875098340851847521396143139149301 : Int) * 4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715) * (537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600 : Int) = (-158636803429280633119294079842927098551156265335911431279606762061798357922471307630371965394919564904940640105233421406010538784491978748335064865976789081034771 : Int) * 4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715 * 2327866134992453496782185645703415838125651589236760068299417666267275088432050703806423745788617512524777954783105286870153268248675336114614459872449239449600 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082F04LogY) * q11EdgeS001G012082F04LogP6) / ((1 : Rat) - (q11EdgeS001G012082F04LogY ^ 2))))) = N3.frac (-158636803429280633119294079842927098551156265335911431279606762061798357922471307630371965394919564904940640105233421406010538784491978748335064865976789081034771) (537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G012082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10256520789780745654233644183301716968670378057741004481833753221659480007701944591127088265937245281090234900567957330074413394268875172471541218386378752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-158636803429280633119294079842927098551156265335911431279606762061798357922471307630371965394919564904940640105233421406010538784491978748335064865976789081034771 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600) * (10256520789780745654233644183301716968670378057741004481833753221659480007701944591127088265937245281090234900567957330074413394268875172471541218386378752000000000000000000000 : Int) = (39629913905400086983125170478331623003637744914884349836350009075915798228984283993079420289052147754830567759433872728733516857489544759125804782494710501090992791084525611129 : Int) * 537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082F04LogY) * q11EdgeS001G012082F04LogP6) / ((1 : Rat) - (q11EdgeS001G012082F04LogY ^ 2))))) + ((q11EdgeS001G012082F04LogK : Rat) * L2.lo)) = N3.frac (39629913905400086983125170478331623003637744914884349836350009075915798228984283993079420289052147754830567759433872728733516857489544759125804782494710501090992791084525611129) (10256520789780745654233644183301716968670378057741004481833753221659480007701944591127088265937245281090234900567957330074413394268875172471541218386378752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2327866134992453496782185645703415838125651589236760068299417666267275088432050703806423745788617512524777954783105286870153268248675336114614459872449239449600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1321861514285569814940232905135497822305126862797061447409297932745560667841606463821086640085982080016592675045854172131085226997367268216 : Int) * 2327866134992453496782185645703415838125651589236760068299417666267275088432050703806423745788617512524777954783105286870153268248675336114614459872449239449600 + (67782104333329899357450930907108947604983512799885349727831008511823432632034129602752224311807120848029696081657132875098340851847521396143139149301 : Int) * 4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715) * (537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600 : Int) = (-158636803397965300917295666339784768472071931542409048366059730487540431990008881754372197518448037272885750273443701816284943396196545274781509980958658794057709 : Int) * 4480763176244856317559492880600760545955478523046344731838921959121752693146270442675922727657612032771813163913982811287571942657732402715 * 2327866134992453496782185645703415838125651589236760068299417666267275088432050703806423745788617512524777954783105286870153268248675336114614459872449239449600 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F04LogY) * q11EdgeS001G012082F04LogP6) / ((1 : Rat) - (q11EdgeS001G012082F04LogY ^ 2))))) = N3.frac (-158636803397965300917295666339784768472071931542409048366059730487540431990008881754372197518448037272885750273443701816284943396196545274781509980958658794057709) (537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818614491675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-158636803397965300917295666339784768472071931542409048366059730487540431990008881754372197518448037272885750273443701816284943396196545274781509980958658794057709 : Int) * 818614491675 + (1 : Int) * 537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600) * (537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600 : Int) = (-158636803397308414088816767413802491780222541483653434146846437844021624617061283189704015164676021286815134947877032409748142336985067561033468662859700232482797 : Int) * 537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600 * 818614491675 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F04LogY) * q11EdgeS001G012082F04LogP6) / ((1 : Rat) - (q11EdgeS001G012082F04LogY ^ 2))))) + ((q11EdgeS001G012082F04LogUp - q11EdgeS001G012082F04LogDown) / q11EdgeS001G012082F04LogDown)) = N3.frac (-158636803397308414088816767413802491780222541483653434146846437844021624617061283189704015164676021286815134947877032409748142336985067561033468662859700232482797) (537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G012082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10256520789780745654233644183301716968670378057741004481833753221659480007701944591127088265937245281090234900567957330074413394268875172471541218386378752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-158636803397308414088816767413802491780222541483653434146846437844021624617061283189704015164676021286815134947877032409748142336985067561033468662859700232482797 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600) * (10256520789780745654233644183301716968670378057741004481833753221659480007701944591127088265937245281090234900567957330074413394268875172471541218386378752000000000000000000000 : Int) = (39629913906009908665744336564380209797870567965520697253883930838772451113659748953675779418057777597466699207588692462708388277259524142878696869151466956787229013187324352391 : Int) * 537737077183256757756684884157489058607025517113691575777165480907740545427803712579283885277170645393223707554897321267005404965444002642475940230535774312857600 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F04LogY) * q11EdgeS001G012082F04LogP6) / ((1 : Rat) - (q11EdgeS001G012082F04LogY ^ 2))))) + ((q11EdgeS001G012082F04LogUp - q11EdgeS001G012082F04LogDown) / q11EdgeS001G012082F04LogDown)) + ((q11EdgeS001G012082F04LogK : Rat) * L2.hi)) = N3.frac (39629913906009908665744336564380209797870567965520697253883930838772451113659748953675779418057777597466699207588692462708388277259524142878696869151466956787229013187324352391) (10256520789780745654233644183301716968670378057741004481833753221659480007701944591127088265937245281090234900567957330074413394268875172471541218386378752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10256520789780745654233644183301716968670378057741004481833753221659480007701944591127088265937245281090234900567957330074413394268875172471541218386378752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248375452050 : Int) * 10256520789780745654233644183301716968670378057741004481833753221659480007701944591127088265937245281090234900567957330074413394268875172471541218386378752000000000000000000000 ≤ (39629913905400086983125170478331623003637744914884349836350009075915798228984283993079420289052147754830567759433872728733516857489544759125804782494710501090992791084525611129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4188576157014132634618457149530212298517142021090337516815639776201742359018490060772372079165311716320060301406942891858134913817807744325171073923266017228255097207971119104 rfl
  have hInt115 : (39629913905400086983125170478331623003637744914884349836350009075915798228984283993079420289052147754830567759433872728733516857489544759125804782494710501090992791084525611129 : Int) * 1099511627776 < ((4248375452050 : Int)+1) * 10256520789780745654233644183301716968670378057741004481833753221659480007701944591127088265937245281090234900567957330074413394268875172471541218386378752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6067944632766613019615187033771504670153236036650666965018113445457737648683454530354716186771933564770174599161014438216278480451067428146370144463112734771744902792028880895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082F04LogY) * q11EdgeS001G012082F04LogP6) / ((1 : Rat) - (q11EdgeS001G012082F04LogY ^ 2))))) + ((q11EdgeS001G012082F04LogK : Rat) * L2.lo))) = N3.frac (4248375452050) 1099511627776 := root129_rdn_cert (4248375452050 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10256520789780745654233644183301716968670378057741004481833753221659480007701944591127088265937245281090234900567957330074413394268875172471541218386378752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248375452116 : Int)-1) * 10256520789780745654233644183301716968670378057741004481833753221659480007701944591127088265937245281090234900567957330074413394268875172471541218386378752000000000000000000000 < (39629913906009908665744336564380209797870567965520697253883930838772451113659748953675779418057777597466699207588692462708388277259524142878696869151466956787229013187324352391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8020755730964215476408135186267450867886989951701287373171549348862026173346617269569279338219983877664789127047881868611484014444667481314532269773763098089168707513447612415 rfl
  have hInt119 : (39629913906009908665744336564380209797870567965520697253883930838772451113659748953675779418057777597466699207588692462708388277259524142878696869151466956787229013187324352391 : Int) * 1099511627776 ≤ (4248375452116 : Int) * 10256520789780745654233644183301716968670378057741004481833753221659480007701944591127088265937245281090234900567957330074413394268875172471541218386378752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2235765058816530177825508997034266100783388106039717108662203872797453834355327321557808927717261403425445773520075461462929379824207691157008948612615653910831292486552387584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F04LogY) * q11EdgeS001G012082F04LogP6) / ((1 : Rat) - (q11EdgeS001G012082F04LogY ^ 2))))) + ((q11EdgeS001G012082F04LogUp - q11EdgeS001G012082F04LogDown) / q11EdgeS001G012082F04LogDown)) + ((q11EdgeS001G012082F04LogK : Rat) * L2.hi))) = N3.frac (4248375452116) 1099511627776 := root129_rup_cert (4248375452116 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G012082F04LogPositive.lo = N3.frac (2124187726025) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G012082F04LogPositive.hi = N3.frac (1062093863029) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248375452050 : Int) * 549755813888 = (2124187726025 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082F04LogY) * q11EdgeS001G012082F04LogP6) / ((1 : Rat) - (q11EdgeS001G012082F04LogY ^ 2))))) + ((q11EdgeS001G012082F04LogK : Rat) * L2.lo))) = q11EdgeS001G012082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248375452116 : Int) * 274877906944 = (1062093863029 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G012082F04LogY * q11EdgeS001G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F04LogY) * q11EdgeS001G012082F04LogP6) / ((1 : Rat) - (q11EdgeS001G012082F04LogY ^ 2))))) + ((q11EdgeS001G012082F04LogUp - q11EdgeS001G012082F04LogDown) / q11EdgeS001G012082F04LogDown)) + ((q11EdgeS001G012082F04LogK : Rat) * L2.hi))) = q11EdgeS001G012082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G012082F04LogValue : QI := ⟨((2124187726025 : Rat) / 549755813888), ((1062093863029 : Rat) / 274877906944)⟩
theorem q11EdgeS001G012082F04LogValue_exact : logI q11EdgeS001G012082F04LogArgument = q11EdgeS001G012082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082F04LogArgument q11EdgeS001G012082F04LogK q11EdgeS001G012082F04LogPositive q11EdgeS001G012082F04LogValue q11EdgeS001G012082F04LogK_exact q11EdgeS001G012082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F04LogArgument = N3.frac (1195111216522951596131869519824265616501268841) (25081225129749536167070217430032246025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt7 : (0 : Int) * 25081225129749536167070217430032246025000000 < (1195111216522951596131869519824265616501268841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195111216522951596131869519824265616501268840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082F04LogPositive.lo = N3.frac (2124187726025) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G012082F04LogPositive.hi = N3.frac (1062093863029) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G012082F04LogValue.lo = N3.frac (2124187726025) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G012082F04LogValue.hi = N3.frac (1062093863029) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124187726025 : Int) * 549755813888 = (2124187726025 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G012082F04LogPositive.lo = q11EdgeS001G012082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1062093863029 : Int) * 274877906944 = (1062093863029 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G012082F04LogPositive.hi = q11EdgeS001G012082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082F04AtanMagnitude : Rat := ((34567302655563910410221 : Rat) / 461306450850000000000)
def q11EdgeS001G012082F04AtanReduced : Rat := ((461306450850000000000 : Rat) / 34567302655563910410221)
def q11EdgeS001G012082F04AtanRatio : Rat := ((461306450850000000000 : Rat) / 34567302655563910410221)
def q11EdgeS001G012082F04AtanDown : Rat := ((14673167059 : Rat) / 1099511627776)
def q11EdgeS001G012082F04AtanUp : Rat := ((3668291765 : Rat) / 274877906944)
def q11EdgeS001G012082F04AtanIndex : Nat := 0
theorem q11EdgeS001G012082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082F04AtanArgument = q11EdgeS001G012082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082F04AtanArgument = N3.frac (34567302655563910410221) (461306450850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt5 : (0 : Int) * 461306450850000000000 ≤ (34567302655563910410221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34567302655563910410221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082F04AtanMagnitude = N3.frac (34567302655563910410221) (461306450850000000000) := rfl
  have hInt8 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34567302655563910410221 : Int) * 461306450850000000000 = (34567302655563910410221 : Int) * 461306450850000000000 := rfl
  have hBridge11 : q11EdgeS001G012082F04AtanArgument = q11EdgeS001G012082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082F04AtanMagnitude = q11EdgeS001G012082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G012082F04AtanMagnitude = N3.frac (34567302655563910410221) (461306450850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt5 : (1 : Int) * 461306450850000000000 < (34567302655563910410221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34105996204713910410220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34567302655563910410221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34567302655563910410221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 461306450850000000000 * (34567302655563910410221 : Int) = (461306450850000000000 : Int) * 1 * (34567302655563910410221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082F04AtanMagnitude) = N3.frac (461306450850000000000) (34567302655563910410221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082F04AtanReduced = N3.frac (461306450850000000000) (34567302655563910410221) := rfl
  have hInt14 : (34567302655563910410221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34567302655563910410221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (461306450850000000000 : Int) * 34567302655563910410221 = (461306450850000000000 : Int) * 34567302655563910410221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082F04AtanMagnitude) = q11EdgeS001G012082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082F04AtanIndex_exact : atIdx q11EdgeS001G012082F04AtanReduced = q11EdgeS001G012082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G012082F04AtanReduced = N3.frac (461306450850000000000) (34567302655563910410221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34567302655563910410221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34567302655563910410220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (461306450850000000000 : Int) * 8 < (1 : Int) * 34567302655563910410221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30876851048763910410220 rfl
  have hBridge13 : q11EdgeS001G012082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082F04AtanIndex]
theorem q11EdgeS001G012082F04AtanRatio_exact : (q11EdgeS001G012082F04AtanReduced - (q11EdgeS001G012082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082F04AtanReduced * ((q11EdgeS001G012082F04AtanIndex : Rat) / 4)) = q11EdgeS001G012082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G012082F04AtanReduced = N3.frac (461306450850000000000) (34567302655563910410221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34567302655563910410221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34567302655563910410221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((461306450850000000000 : Int) * 1 - (0 : Int) * 34567302655563910410221) * (34567302655563910410221 : Int) = (461306450850000000000 : Int) * 34567302655563910410221 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082F04AtanReduced - ((q11EdgeS001G012082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (461306450850000000000) (34567302655563910410221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34567302655563910410221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (461306450850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34567302655563910410221 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082F04AtanReduced * ((q11EdgeS001G012082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082F04AtanReduced * ((q11EdgeS001G012082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34567302655563910410221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34567302655563910410221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (461306450850000000000 : Int) * 1 * (34567302655563910410221 : Int) = (461306450850000000000 : Int) * 34567302655563910410221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082F04AtanReduced - ((q11EdgeS001G012082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082F04AtanReduced * ((q11EdgeS001G012082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (461306450850000000000) (34567302655563910410221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082F04AtanRatio = N3.frac (461306450850000000000) (34567302655563910410221) := rfl
  have hInt35 : (34567302655563910410221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34567302655563910410221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (461306450850000000000 : Int) * 34567302655563910410221 = (461306450850000000000 : Int) * 34567302655563910410221 := rfl
  have hBridge38 : ((q11EdgeS001G012082F04AtanReduced - ((q11EdgeS001G012082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082F04AtanReduced * ((q11EdgeS001G012082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082F04AtanDown_exact : rdn q11EdgeS001G012082F04AtanRatio = q11EdgeS001G012082F04AtanDown := by
  have hBridge1 : q11EdgeS001G012082F04AtanRatio = N3.frac (461306450850000000000) (34567302655563910410221) := rfl
  have hInt2 : 0 < (34567302655563910410221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14673167059 : Int) * 34567302655563910410221 ≤ (461306450850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33549245509118045889961 rfl
  have hInt4 : (461306450850000000000 : Int) * 1099511627776 < ((14673167059 : Int)+1) * 34567302655563910410221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1018057146445864520259 rfl
  have hBridge5 : (rdn q11EdgeS001G012082F04AtanRatio) = N3.frac (14673167059) 1099511627776 := root129_rdn_cert (14673167059 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14673167059 : Int) * 1099511627776 = (14673167059 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082F04AtanRatio) = q11EdgeS001G012082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082F04AtanUp_exact : rup q11EdgeS001G012082F04AtanRatio = q11EdgeS001G012082F04AtanUp := by
  have hBridge1 : q11EdgeS001G012082F04AtanRatio = N3.frac (461306450850000000000) (34567302655563910410221) := rfl
  have hInt2 : 0 < (34567302655563910410221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14673167060 : Int)-1) * 34567302655563910410221 < (461306450850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33549245509118045889960 rfl
  have hInt4 : (461306450850000000000 : Int) * 1099511627776 ≤ (14673167060 : Int) * 34567302655563910410221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1018057146445864520260 rfl
  have hBridge5 : (rup q11EdgeS001G012082F04AtanRatio) = N3.frac (14673167060) 1099511627776 := root129_rup_cert (14673167060 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082F04AtanUp = N3.frac (3668291765) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14673167060 : Int) * 274877906944 = (3668291765 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082F04AtanRatio) = q11EdgeS001G012082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082F04AtanH0 : Rat := ((8946964720703257586571752880853577496940329837886821165974669838126799637735404371666172506353544645988781438192126160081133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G012082F04AtanH1 : Rat := ((2466801439070627073569608216068693675544218311698895955287117496887605578425231735762832791489333147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G012082F04AtanH2 : Rat := ((1224269278793763874264796760208979517751041247312790470932922995094997598493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G012082F04AtanH3 : Rat := ((144668623152493376723248204256410471816520737975855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G012082F04AtanH4 : Rat := ((13296246299277049017382607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G012082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082F04AtanP1 : Rat := ((215301831541322709481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G012082F04AtanP2 : Rat := ((46354878665048102319310995221851127289361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G012082F04AtanP3 : Rat := ((9980290277460640649049842930383547077380587040682115625131641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G012082F04AtanP4 : Rat := ((2148774776051331736575334853651730621327433636184909128136950327950257003423788321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G012082F04AtanP5 : Rat := ((462635144853647256709615149410659849944173539483300770672330037530604174916059540551376738613123771401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G012082F04AtanP6 : Rat := ((99606194022375391511018423180525266114908841148346356831830064050238915347200960810221967625405197443114009390998579352881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G012082F04AtanH6_exact : hsum (-q11EdgeS001G012082F04AtanDown ^ 2) 6 0 = q11EdgeS001G012082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14673167059 : Int) * (14673167059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04AtanDown ^ 2) = (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) := pow_two q11EdgeS001G012082F04AtanDown
  have hBridge8 : (q11EdgeS001G012082F04AtanDown ^ 2) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F04AtanDown ^ 2)) = N3.frac (-215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082F04AtanH5_exact : hsum (-q11EdgeS001G012082F04AtanDown ^ 2) 5 1 = q11EdgeS001G012082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14673167059 : Int) * (14673167059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04AtanDown ^ 2) = (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) := pow_two q11EdgeS001G012082F04AtanDown
  have hBridge8 : (q11EdgeS001G012082F04AtanDown ^ 2) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F04AtanDown ^ 2)) = N3.frac (-215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-215301831541322709481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH6)) = q11EdgeS001G012082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F04AtanDown ^ 2) 5 0 q11EdgeS001G012082F04AtanH6 q11EdgeS001G012082F04AtanH5 q11EdgeS001G012082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b51d30041af0357d : q11EdgeS001G012082F04AtanH4 = N3.frac (13296246299277049017382607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanH4_exact : hsum (-q11EdgeS001G012082F04AtanDown ^ 2) 4 2 = q11EdgeS001G012082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14673167059 : Int) * (14673167059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04AtanDown ^ 2) = (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) := pow_two q11EdgeS001G012082F04AtanDown
  have hBridge8 : (q11EdgeS001G012082F04AtanDown ^ 2) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F04AtanDown ^ 2)) = N3.frac (-215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F04AtanH4 = N3.frac (13296246299277049017382607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b51d30041af0357d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-215301831541322709481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-215301831541322709481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH5) = N3.frac (-215301831541322709481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-215301831541322709481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296246299277049017382607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH5)) = N3.frac (13296246299277049017382607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296246299277049017382607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296246299277049017382607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH5)) = q11EdgeS001G012082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F04AtanDown ^ 2) 4 1 q11EdgeS001G012082F04AtanH5 q11EdgeS001G012082F04AtanH4 q11EdgeS001G012082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0241b032e8a78268 : q11EdgeS001G012082F04AtanH3 = N3.frac (144668623152493376723248204256410471816520737975855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanH3_exact : hsum (-q11EdgeS001G012082F04AtanDown ^ 2) 3 3 = q11EdgeS001G012082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14673167059 : Int) * (14673167059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04AtanDown ^ 2) = (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) := pow_two q11EdgeS001G012082F04AtanDown
  have hBridge8 : (q11EdgeS001G012082F04AtanDown ^ 2) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F04AtanDown ^ 2)) = N3.frac (-215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F04AtanH3 = N3.frac (144668623152493376723248204256410471816520737975855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0241b032e8a78268
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F04AtanH4 = N3.frac (13296246299277049017382607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b51d30041af0357d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-215301831541322709481 : Int) * (13296246299277049017382607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2862706180858882702370597500221018488083396967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH4) = N3.frac (-2862706180858882702370597500221018488083396967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2862706180858882702370597500221018488083396967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144668623152493376723248204256410471816520737975855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH4)) = N3.frac (144668623152493376723248204256410471816520737975855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144668623152493376723248204256410471816520737975855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144668623152493376723248204256410471816520737975855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH4)) = q11EdgeS001G012082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F04AtanDown ^ 2) 3 2 q11EdgeS001G012082F04AtanH4 q11EdgeS001G012082F04AtanH3 q11EdgeS001G012082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_abf2eaf4fc2a1e03 : q11EdgeS001G012082F04AtanH2 = N3.frac (1224269278793763874264796760208979517751041247312790470932922995094997598493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanH2_exact : hsum (-q11EdgeS001G012082F04AtanDown ^ 2) 2 4 = q11EdgeS001G012082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14673167059 : Int) * (14673167059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04AtanDown ^ 2) = (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) := pow_two q11EdgeS001G012082F04AtanDown
  have hBridge8 : (q11EdgeS001G012082F04AtanDown ^ 2) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F04AtanDown ^ 2)) = N3.frac (-215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F04AtanH2 = N3.frac (1224269278793763874264796760208979517751041247312790470932922995094997598493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_abf2eaf4fc2a1e03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F04AtanH3 = N3.frac (144668623152493376723248204256410471816520737975855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0241b032e8a78268
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-215301831541322709481 : Int) * (144668623152493376723248204256410471816520737975855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-31147419531293227285681561172602743481018644402693409070020480157581255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH3) = N3.frac (-31147419531293227285681561172602743481018644402693409070020480157581255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-31147419531293227285681561172602743481018644402693409070020480157581255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224269278793763874264796760208979517751041247312790470932922995094997598493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH3)) = N3.frac (1224269278793763874264796760208979517751041247312790470932922995094997598493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224269278793763874264796760208979517751041247312790470932922995094997598493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224269278793763874264796760208979517751041247312790470932922995094997598493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH3)) = q11EdgeS001G012082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F04AtanDown ^ 2) 2 3 q11EdgeS001G012082F04AtanH3 q11EdgeS001G012082F04AtanH2 q11EdgeS001G012082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_82a132701e1d9a77 : q11EdgeS001G012082F04AtanH1 = N3.frac (2466801439070627073569608216068693675544218311698895955287117496887605578425231735762832791489333147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanH1_exact : hsum (-q11EdgeS001G012082F04AtanDown ^ 2) 1 5 = q11EdgeS001G012082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14673167059 : Int) * (14673167059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04AtanDown ^ 2) = (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) := pow_two q11EdgeS001G012082F04AtanDown
  have hBridge8 : (q11EdgeS001G012082F04AtanDown ^ 2) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F04AtanDown ^ 2)) = N3.frac (-215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F04AtanH1 = N3.frac (2466801439070627073569608216068693675544218311698895955287117496887605578425231735762832791489333147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_82a132701e1d9a77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F04AtanH2 = N3.frac (1224269278793763874264796760208979517751041247312790470932922995094997598493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_abf2eaf4fc2a1e03
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-215301831541322709481 : Int) * (1224269278793763874264796760208979517751041247312790470932922995094997598493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-263587418024071596641854557139016821905411623037994001715560147058204851408099513688418922412133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH2) = N3.frac (-263587418024071596641854557139016821905411623037994001715560147058204851408099513688418922412133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-263587418024071596641854557139016821905411623037994001715560147058204851408099513688418922412133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466801439070627073569608216068693675544218311698895955287117496887605578425231735762832791489333147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH2)) = N3.frac (2466801439070627073569608216068693675544218311698895955287117496887605578425231735762832791489333147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466801439070627073569608216068693675544218311698895955287117496887605578425231735762832791489333147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466801439070627073569608216068693675544218311698895955287117496887605578425231735762832791489333147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH2)) = q11EdgeS001G012082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F04AtanDown ^ 2) 1 4 q11EdgeS001G012082F04AtanH2 q11EdgeS001G012082F04AtanH1 q11EdgeS001G012082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_207f8ec42b74ec82 : q11EdgeS001G012082F04AtanH0 = N3.frac (8946964720703257586571752880853577496940329837886821165974669838126799637735404371666172506353544645988781438192126160081133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanH0_exact : hsum (-q11EdgeS001G012082F04AtanDown ^ 2) 0 6 = q11EdgeS001G012082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14673167059 : Int) * (14673167059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F04AtanDown ^ 2) = (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) := pow_two q11EdgeS001G012082F04AtanDown
  have hBridge8 : (q11EdgeS001G012082F04AtanDown ^ 2) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F04AtanDown ^ 2)) = N3.frac (-215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F04AtanH0 = N3.frac (8946964720703257586571752880853577496940329837886821165974669838126799637735404371666172506353544645988781438192126160081133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_207f8ec42b74ec82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F04AtanH1 = N3.frac (2466801439070627073569608216068693675544218311698895955287117496887605578425231735762832791489333147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_82a132701e1d9a77
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-215301831541322709481 : Int) * (2466801439070627073569608216068693675544218311698895955287117496887605578425231735762832791489333147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-531106867880676586007050136858647612100734266438305983564832286544372552950367725548642762132939936623052693443904466707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH1) = N3.frac (-531106867880676586007050136858647612100734266438305983564832286544372552950367725548642762132939936623052693443904466707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-531106867880676586007050136858647612100734266438305983564832286544372552950367725548642762132939936623052693443904466707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946964720703257586571752880853577496940329837886821165974669838126799637735404371666172506353544645988781438192126160081133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH1)) = N3.frac (8946964720703257586571752880853577496940329837886821165974669838126799637735404371666172506353544645988781438192126160081133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946964720703257586571752880853577496940329837886821165974669838126799637735404371666172506353544645988781438192126160081133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946964720703257586571752880853577496940329837886821165974669838126799637735404371666172506353544645988781438192126160081133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082F04AtanDown ^ 2)) * q11EdgeS001G012082F04AtanH1)) = q11EdgeS001G012082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F04AtanDown ^ 2) 0 5 q11EdgeS001G012082F04AtanH1 q11EdgeS001G012082F04AtanH0 q11EdgeS001G012082F04AtanH1_exact hBridge33
theorem q11EdgeS001G012082F04AtanP0_exact : (q11EdgeS001G012082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G012082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_07715f29dced306f : q11EdgeS001G012082F04AtanP1 = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanP1_exact : (q11EdgeS001G012082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G012082F04AtanP1 = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07715f29dced306f
  have hBridge2 : q11EdgeS001G012082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14673167059 : Int) * (14673167059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F04AtanDown ^ 2) = (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) := pow_two q11EdgeS001G012082F04AtanDown
  have hBridge10 : (q11EdgeS001G012082F04AtanDown ^ 2) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (215301831541322709481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F04AtanP0 * (q11EdgeS001G012082F04AtanDown ^ 2)) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (215301831541322709481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (215301831541322709481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F04AtanP0 * (q11EdgeS001G012082F04AtanDown ^ 2)) = q11EdgeS001G012082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F04AtanDown ^ 2) 0 q11EdgeS001G012082F04AtanP0 q11EdgeS001G012082F04AtanP1 q11EdgeS001G012082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_70c92efb43884b4f : q11EdgeS001G012082F04AtanP2 = N3.frac (46354878665048102319310995221851127289361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanP2_exact : (q11EdgeS001G012082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G012082F04AtanP2 = N3.frac (46354878665048102319310995221851127289361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70c92efb43884b4f
  have hBridge2 : q11EdgeS001G012082F04AtanP1 = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_07715f29dced306f
  have hBridge3 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14673167059 : Int) * (14673167059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F04AtanDown ^ 2) = (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) := pow_two q11EdgeS001G012082F04AtanDown
  have hBridge10 : (q11EdgeS001G012082F04AtanDown ^ 2) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (215301831541322709481 : Int) * (215301831541322709481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (46354878665048102319310995221851127289361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F04AtanP1 * (q11EdgeS001G012082F04AtanDown ^ 2)) = N3.frac (46354878665048102319310995221851127289361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46354878665048102319310995221851127289361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (46354878665048102319310995221851127289361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F04AtanP1 * (q11EdgeS001G012082F04AtanDown ^ 2)) = q11EdgeS001G012082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F04AtanDown ^ 2) 1 q11EdgeS001G012082F04AtanP1 q11EdgeS001G012082F04AtanP2 q11EdgeS001G012082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9e299e1e665468cc : q11EdgeS001G012082F04AtanP3 = N3.frac (9980290277460640649049842930383547077380587040682115625131641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanP3_exact : (q11EdgeS001G012082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G012082F04AtanP3 = N3.frac (9980290277460640649049842930383547077380587040682115625131641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e299e1e665468cc
  have hBridge2 : q11EdgeS001G012082F04AtanP2 = N3.frac (46354878665048102319310995221851127289361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70c92efb43884b4f
  have hBridge3 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14673167059 : Int) * (14673167059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F04AtanDown ^ 2) = (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) := pow_two q11EdgeS001G012082F04AtanDown
  have hBridge10 : (q11EdgeS001G012082F04AtanDown ^ 2) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46354878665048102319310995221851127289361 : Int) * (215301831541322709481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9980290277460640649049842930383547077380587040682115625131641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F04AtanP2 * (q11EdgeS001G012082F04AtanDown ^ 2)) = N3.frac (9980290277460640649049842930383547077380587040682115625131641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9980290277460640649049842930383547077380587040682115625131641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9980290277460640649049842930383547077380587040682115625131641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F04AtanP2 * (q11EdgeS001G012082F04AtanDown ^ 2)) = q11EdgeS001G012082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F04AtanDown ^ 2) 2 q11EdgeS001G012082F04AtanP2 q11EdgeS001G012082F04AtanP3 q11EdgeS001G012082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6226e6d0a2092a52 : q11EdgeS001G012082F04AtanP4 = N3.frac (2148774776051331736575334853651730621327433636184909128136950327950257003423788321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanP4_exact : (q11EdgeS001G012082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G012082F04AtanP4 = N3.frac (2148774776051331736575334853651730621327433636184909128136950327950257003423788321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6226e6d0a2092a52
  have hBridge2 : q11EdgeS001G012082F04AtanP3 = N3.frac (9980290277460640649049842930383547077380587040682115625131641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e299e1e665468cc
  have hBridge3 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14673167059 : Int) * (14673167059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F04AtanDown ^ 2) = (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) := pow_two q11EdgeS001G012082F04AtanDown
  have hBridge10 : (q11EdgeS001G012082F04AtanDown ^ 2) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9980290277460640649049842930383547077380587040682115625131641 : Int) * (215301831541322709481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2148774776051331736575334853651730621327433636184909128136950327950257003423788321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F04AtanP3 * (q11EdgeS001G012082F04AtanDown ^ 2)) = N3.frac (2148774776051331736575334853651730621327433636184909128136950327950257003423788321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2148774776051331736575334853651730621327433636184909128136950327950257003423788321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2148774776051331736575334853651730621327433636184909128136950327950257003423788321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F04AtanP3 * (q11EdgeS001G012082F04AtanDown ^ 2)) = q11EdgeS001G012082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F04AtanDown ^ 2) 3 q11EdgeS001G012082F04AtanP3 q11EdgeS001G012082F04AtanP4 q11EdgeS001G012082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6eb952fa51984bfe : q11EdgeS001G012082F04AtanP5 = N3.frac (462635144853647256709615149410659849944173539483300770672330037530604174916059540551376738613123771401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanP5_exact : (q11EdgeS001G012082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G012082F04AtanP5 = N3.frac (462635144853647256709615149410659849944173539483300770672330037530604174916059540551376738613123771401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6eb952fa51984bfe
  have hBridge2 : q11EdgeS001G012082F04AtanP4 = N3.frac (2148774776051331736575334853651730621327433636184909128136950327950257003423788321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6226e6d0a2092a52
  have hBridge3 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14673167059 : Int) * (14673167059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F04AtanDown ^ 2) = (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) := pow_two q11EdgeS001G012082F04AtanDown
  have hBridge10 : (q11EdgeS001G012082F04AtanDown ^ 2) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2148774776051331736575334853651730621327433636184909128136950327950257003423788321 : Int) * (215301831541322709481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (462635144853647256709615149410659849944173539483300770672330037530604174916059540551376738613123771401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F04AtanP4 * (q11EdgeS001G012082F04AtanDown ^ 2)) = N3.frac (462635144853647256709615149410659849944173539483300770672330037530604174916059540551376738613123771401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (462635144853647256709615149410659849944173539483300770672330037530604174916059540551376738613123771401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (462635144853647256709615149410659849944173539483300770672330037530604174916059540551376738613123771401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F04AtanP4 * (q11EdgeS001G012082F04AtanDown ^ 2)) = q11EdgeS001G012082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F04AtanDown ^ 2) 4 q11EdgeS001G012082F04AtanP4 q11EdgeS001G012082F04AtanP5 q11EdgeS001G012082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ee4550c145f5b162 : q11EdgeS001G012082F04AtanP6 = N3.frac (99606194022375391511018423180525266114908841148346356831830064050238915347200960810221967625405197443114009390998579352881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanP6_exact : (q11EdgeS001G012082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G012082F04AtanP6 = N3.frac (99606194022375391511018423180525266114908841148346356831830064050238915347200960810221967625405197443114009390998579352881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ee4550c145f5b162
  have hBridge2 : q11EdgeS001G012082F04AtanP5 = N3.frac (462635144853647256709615149410659849944173539483300770672330037530604174916059540551376738613123771401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6eb952fa51984bfe
  have hBridge3 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14673167059 : Int) * (14673167059 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (215301831541322709481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F04AtanDown ^ 2) = (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanDown) := pow_two q11EdgeS001G012082F04AtanDown
  have hBridge10 : (q11EdgeS001G012082F04AtanDown ^ 2) = N3.frac (215301831541322709481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (462635144853647256709615149410659849944173539483300770672330037530604174916059540551376738613123771401 : Int) * (215301831541322709481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (99606194022375391511018423180525266114908841148346356831830064050238915347200960810221967625405197443114009390998579352881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F04AtanP5 * (q11EdgeS001G012082F04AtanDown ^ 2)) = N3.frac (99606194022375391511018423180525266114908841148346356831830064050238915347200960810221967625405197443114009390998579352881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99606194022375391511018423180525266114908841148346356831830064050238915347200960810221967625405197443114009390998579352881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (99606194022375391511018423180525266114908841148346356831830064050238915347200960810221967625405197443114009390998579352881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F04AtanP5 * (q11EdgeS001G012082F04AtanDown ^ 2)) = q11EdgeS001G012082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F04AtanDown ^ 2) 5 q11EdgeS001G012082F04AtanP5 q11EdgeS001G012082F04AtanP6 q11EdgeS001G012082F04AtanP5_exact hBridge19
def q11EdgeS001G012082F04AtanSeries : QI := ⟨((2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701 : Rat) / (45045 * 2 ^ 520)), ((2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G012082F04AtanShifted : QI := ⟨((2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701 : Rat) / (45045 * 2 ^ 520)), ((2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G012082F04AtanPositive : QI := ⟨((4592922064225665453826724853690575601829412386253157994493852909248166771504366615105602119542533734905099416624800433390693375984577179507865115226462033779180477751360843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4592922064228347551532986603435460752624583490422737948649415105492193024543033567647513492363031244575018255474982747715196463305993191426696526183189056791222208494023905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G012082F04AtanValue : QI := ⟨((856218265045 : Rat) / 549755813888), ((428109132523 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_41d70a9b5097dc7d : q11EdgeS001G012082F04AtanSeries.lo = N3.frac (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cdcc9d31fdd9ede1 : q11EdgeS001G012082F04AtanSeries.hi = N3.frac (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanSeries_exact : atser q11EdgeS001G012082F04AtanRatio = q11EdgeS001G012082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082F04AtanRatio q11EdgeS001G012082F04AtanDown q11EdgeS001G012082F04AtanUp q11EdgeS001G012082F04AtanH0 q11EdgeS001G012082F04AtanP6 q11EdgeS001G012082F04AtanSeries
    q11EdgeS001G012082F04AtanDown_exact q11EdgeS001G012082F04AtanUp_exact q11EdgeS001G012082F04AtanH0_exact q11EdgeS001G012082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F04AtanDown = N3.frac (14673167059) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082F04AtanUp = N3.frac (3668291765) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G012082F04AtanH0 = N3.frac (8946964720703257586571752880853577496940329837886821165974669838126799637735404371666172506353544645988781438192126160081133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_207f8ec42b74ec82
  have hBridge7 : q11EdgeS001G012082F04AtanP6 = N3.frac (99606194022375391511018423180525266114908841148346356831830064050238915347200960810221967625405197443114009390998579352881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ee4550c145f5b162
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14673167059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14673167059 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14673167059 : Int) * (8946964720703257586571752880853577496940329837886821165974669838126799637735404371666172506353544645988781438192126160081133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (131280308017858174533276485111229065130408521065875714502803497097203018709512268784376675364838299507408404282431350085274641502997847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanH0) = N3.frac (131280308017858174533276485111229065130408521065875714502803497097203018709512268784376675364838299507408404282431350085274641502997847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14673167059 : Int) * (99606194022375391511018423180525266114908841148346356831830064050238915347200960810221967625405197443114009390998579352881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1461538325001481303651703762554605345074489316725779495387468498507825773752438686013698925839259994649691508977417005676491025946979 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanP6) = N3.frac (1461538325001481303651703762554605345074489316725779495387468498507825773752438686013698925839259994649691508977417005676491025946979) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1461538325001481303651703762554605345074489316725779495387468498507825773752438686013698925839259994649691508977417005676491025946979 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1461538325001481303651703762554605345074489316725779495387468498507825773752438686013698925839259994649691508977417005676491025946979 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanP6) / (13 : Rat)) = N3.frac (1461538325001481303651703762554605345074489316725779495387468498507825773752438686013698925839259994649691508977417005676491025946979) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((131280308017858174533276485111229065130408521065875714502803497097203018709512268784376675364838299507408404282431350085274641502997847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1461538325001481303651703762554605345074489316725779495387468498507825773752438686013698925839259994649691508977417005676491025946979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanH0) - ((q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanP6) / (13 : Rat))) = N3.frac (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((131280308017858174533276485111229065130408521065875714502803497097203018709512268784376675364838299507408404282431350085274641502997847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1461538325001481303651703762554605345074489316725779495387468498507825773752438686013698925839259994649691508977417005676491025946979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2063206001606752179393779640090846363322440130382822758581733375849925295569315940833487154723658925719965104796016696976656466150514933689560354065726919122171 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanH0) + ((q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanP6) / (13 : Rat))) = N3.frac (2063206001606752179393779640090846363322440130382822758581733375849925295569315940833487154723658925719965104796016696976656466150514933689560354065726919122171) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3668291765 : Int) * 1099511627776 - (14673167059 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G012082F04AtanUp - q11EdgeS001G012082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2063206001606752179393779640090846363322440130382822758581733375849925295569315940833487154723658925719965104796016696976656466150514933689560354065726919122171 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanH0) + ((q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G012082F04AtanUp - q11EdgeS001G012082F04AtanDown)) = N3.frac (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082F04AtanSeries.lo = N3.frac (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41d70a9b5097dc7d
  have hBridge52 : q11EdgeS001G012082F04AtanSeries.hi = N3.frac (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdcc9d31fdd9ede1
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanH0) - ((q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanP6) / (13 : Rat))) = q11EdgeS001G012082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanH0) + ((q11EdgeS001G012082F04AtanDown * q11EdgeS001G012082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G012082F04AtanUp - q11EdgeS001G012082F04AtanDown)) = q11EdgeS001G012082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ca009b2684258d0e : q11EdgeS001G012082F04AtanShifted.lo = N3.frac (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1235a487eb449af9 : q11EdgeS001G012082F04AtanShifted.hi = N3.frac (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanShifted_exact : atanS q11EdgeS001G012082F04AtanReduced = q11EdgeS001G012082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082F04AtanReduced q11EdgeS001G012082F04AtanRatio q11EdgeS001G012082F04AtanIndex q11EdgeS001G012082F04AtanSeries q11EdgeS001G012082F04AtanShifted
    q11EdgeS001G012082F04AtanIndex_exact q11EdgeS001G012082F04AtanRatio_exact q11EdgeS001G012082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F04AtanSeries.lo = N3.frac (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41d70a9b5097dc7d
  have hBridge5 : q11EdgeS001G012082F04AtanSeries.hi = N3.frac (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cdcc9d31fdd9ede1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082F04AtanSeries.lo) = N3.frac (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082F04AtanSeries.hi) = N3.frac (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082F04AtanShifted.lo = N3.frac (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca009b2684258d0e
  have hBridge17 : q11EdgeS001G012082F04AtanShifted.hi = N3.frac (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1235a487eb449af9
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082F04AtanSeries.lo) = q11EdgeS001G012082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082F04AtanSeries.hi) = q11EdgeS001G012082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b5182c8d0b8b0dc4 : q11EdgeS001G012082F04AtanPositive.lo = N3.frac (4592922064225665453826724853690575601829412386253157994493852909248166771504366615105602119542533734905099416624800433390693375984577179507865115226462033779180477751360843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_814c95f9b4dbc75e : q11EdgeS001G012082F04AtanPositive.hi = N3.frac (4592922064228347551532986603435460752624583490422737948649415105492193024543033567647513492363031244575018255474982747715196463305993191426696526183189056791222208494023905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F04AtanPositive_exact : atanP q11EdgeS001G012082F04AtanMagnitude = q11EdgeS001G012082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082F04AtanMagnitude q11EdgeS001G012082F04AtanReduced q11EdgeS001G012082F04AtanShifted q11EdgeS001G012082F04AtanPositive
    q11EdgeS001G012082F04AtanReduced_exact q11EdgeS001G012082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F04AtanMagnitude = N3.frac (34567302655563910410221) (461306450850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt7 : (1 : Int) * 461306450850000000000 < (34567302655563910410221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34105996204713910410220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082F04AtanShifted.lo = N3.frac (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca009b2684258d0e
  have hBridge24 : q11EdgeS001G012082F04AtanShifted.hi = N3.frac (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1235a487eb449af9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2063206001747371342842763510153430410538473306625268361918077001340376020815640810808623497081978114132460100636911101089020227478840387754033894877348760100091 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4592922064225665453826724853690575601829412386253157994493852909248166771504366615105602119542533734905099416624800433390693375984577179507865115226462033779180477751360843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082F04AtanShifted.hi) = N3.frac (4592922064225665453826724853690575601829412386253157994493852909248166771504366615105602119542533734905099416624800433390693375984577179507865115226462033779180477751360843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2063206001606752179393769511630254103057005824075748255166692009638960385917412905676792495491046821319871029862460630904893543788357720189711015982917106557701 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4592922064228347551532986603435460752624583490422737948649415105492193024543033567647513492363031244575018255474982747715196463305993191426696526183189056791222208494023905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082F04AtanShifted.lo) = N3.frac (4592922064228347551532986603435460752624583490422737948649415105492193024543033567647513492363031244575018255474982747715196463305993191426696526183189056791222208494023905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082F04AtanPositive.lo = N3.frac (4592922064225665453826724853690575601829412386253157994493852909248166771504366615105602119542533734905099416624800433390693375984577179507865115226462033779180477751360843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5182c8d0b8b0dc4
  have hBridge46 : q11EdgeS001G012082F04AtanPositive.hi = N3.frac (4592922064228347551532986603435460752624583490422737948649415105492193024543033567647513492363031244575018255474982747715196463305993191426696526183189056791222208494023905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_814c95f9b4dbc75e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4592922064225665453826724853690575601829412386253157994493852909248166771504366615105602119542533734905099416624800433390693375984577179507865115226462033779180477751360843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4592922064225665453826724853690575601829412386253157994493852909248166771504366615105602119542533734905099416624800433390693375984577179507865115226462033779180477751360843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082F04AtanShifted.hi) = q11EdgeS001G012082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4592922064228347551532986603435460752624583490422737948649415105492193024543033567647513492363031244575018255474982747715196463305993191426696526183189056791222208494023905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4592922064228347551532986603435460752624583490422737948649415105492193024543033567647513492363031244575018255474982747715196463305993191426696526183189056791222208494023905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082F04AtanShifted.lo) = q11EdgeS001G012082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082F04AtanValue_exact : atanI q11EdgeS001G012082F04AtanArgument = q11EdgeS001G012082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082F04AtanArgument q11EdgeS001G012082F04AtanMagnitude q11EdgeS001G012082F04AtanPositive q11EdgeS001G012082F04AtanValue
    q11EdgeS001G012082F04AtanMagnitude_exact q11EdgeS001G012082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F04AtanArgument = N3.frac (34567302655563910410221) (461306450850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt7 : (0 : Int) * 461306450850000000000 ≤ (34567302655563910410221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34567302655563910410221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082F04AtanPositive.lo = N3.frac (4592922064225665453826724853690575601829412386253157994493852909248166771504366615105602119542533734905099416624800433390693375984577179507865115226462033779180477751360843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5182c8d0b8b0dc4
  have hBridge10 : q11EdgeS001G012082F04AtanPositive.hi = N3.frac (4592922064228347551532986603435460752624583490422737948649415105492193024543033567647513492363031244575018255474982747715196463305993191426696526183189056791222208494023905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_814c95f9b4dbc75e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712436530090 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4592922064225665453826724853690575601829412386253157994493852909248166771504366615105602119542533734905099416624800433390693375984577179507865115226462033779180477751360843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2895616603371288512374991471434479719410872121271801084898499147967678797613764817740919541801286506935191762955981709470705310231446813630226937709276575680112748749737951232 rfl
  have hInt13 : (4592922064225665453826724853690575601829412386253157994493852909248166771504366615105602119542533734905099416624800433390693375984577179507865115226462033779180477751360843057 : Int) * 1099511627776 < ((1712436530090 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53380995282345698319891126437504356821100698008395983946998045550128139567206488753418484375120548242042050774537158501498516190741336971516732795992262719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G012082F04AtanPositive.lo) = N3.frac (1712436530090) 1099511627776 := root129_rdn_cert (1712436530090 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712436530092 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4592922064228347551532986603435460752624583490422737948649415105492193024543033567647513492363031244575018255474982747715196463305993191426696526183189056791222208494023905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2895616619583786671604733754532297149113015437753249932731860749072639118927107903438602630951642417729742566526734264606088453953800511778213836460621555385878453218101428223 rfl
  have hInt17 : (4592922064228347551532986603435460752624583490422737948649415105492193024543033567647513492363031244575018255474982747715196463305993191426696526183189056791222208494023905999 : Int) * 1099511627776 ≤ (1712436530092 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53380979069847539090148843339686927118957381526947136113636444445167818253863403055735395224764637447491247203784603366115372468387638823529834044647283014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G012082F04AtanPositive.hi) = N3.frac (1712436530092) 1099511627776 := root129_rup_cert (1712436530092 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082F04AtanValue.lo = N3.frac (856218265045) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G012082F04AtanValue.hi = N3.frac (428109132523) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712436530090 : Int) * 549755813888 = (856218265045 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082F04AtanPositive.lo) = q11EdgeS001G012082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712436530092 : Int) * 274877906944 = (428109132523 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082F04AtanPositive.hi) = q11EdgeS001G012082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082F04 : EV := ⟨⟨((7230313228379 : Rat) / 1099511627776), ((112973644197 : Rat) / 17179869184)⟩, ⟨((2124187726025 : Rat) / 1099511627776), ((1062093863029 : Rat) / 549755813888)⟩, ⟨((856218265045 : Rat) / 549755813888), ((428109132523 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G012082F04AtU_exact : edge q11EdgeS001G012082F04U q11EdgeS001G012082Y = q11EdgeS001G012082F04 := by
  refine q11Edge082_exact q11EdgeS001G012082F04U q11EdgeS001G012082Y q11EdgeS001G012082F04LogArgument q11EdgeS001G012082F04AtanArgument q11EdgeS001G012082F04LogValue q11EdgeS001G012082F04AtanValue q11EdgeS001G012082F04
    q11EdgeS001G012082F04LogArgument_exact q11EdgeS001G012082F04AtanArgument_exact q11EdgeS001G012082F04LogValue_exact q11EdgeS001G012082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F04U = N3.frac (34567302655563910410221) (5008115926149227645000) := rfl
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
  have hInt18 : (0 : Int) * 5008115926149227645000 ≤ (34567302655563910410221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34567302655563910410221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082F04LogValue.lo = N3.frac (2124187726025) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G012082F04LogValue.hi = N3.frac (1062093863029) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124187726025 : Int) * (1099511627776 : Int) = (2124187726025 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.lo) = N3.frac (2124187726025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1062093863029 : Int) * (549755813888 : Int) = (1062093863029 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.hi) = N3.frac (1062093863029) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082F04AtanValue.lo = N3.frac (856218265045) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G012082F04AtanValue.hi = N3.frac (428109132523) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124187726025 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024676098249 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.lo) - (1 : Rat)) = N3.frac (1024676098249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34567302655563910410221 : Int) * (1024676098249 : Int) * (5506481694051247091439129067520000 : Int) = (35420288812095524070002247289803029 : Int) * 5008115926149227645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.lo) - (1 : Rat))) = N3.frac (35420288812095524070002247289803029) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (330918371036733599245139968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (856218265045 : Int) * (330918371036733599245139968 : Int) = (47473438581833361242578125 : Int) * 1001623185229845529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082F04AtanValue.lo) = N3.frac (47473438581833361242578125) (330918371036733599245139968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (330918371036733599245139968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35420288812095524070002247289803029 : Int) * 330918371036733599245139968 + (47473438581833361242578125 : Int) * 5506481694051247091439129067520000) * (5506481694051247091439129067520000 : Int) = (36210246830097231201078747289803029 : Int) * 5506481694051247091439129067520000 * 330918371036733599245139968 := rfl
  have hBridge57 : ((q11EdgeS001G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F04AtanValue.lo)) = N3.frac (36210246830097231201078747289803029) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1062093863029 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512338049141 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.hi) - (1 : Rat)) = N3.frac (512338049141) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2753240847025623545719564533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34567302655563910410221 : Int) * (512338049141 : Int) * (2753240847025623545719564533760000 : Int) = (17710144406618122528817928166670161 : Int) * 5008115926149227645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.hi) - (1 : Rat))) = N3.frac (17710144406618122528817928166670161) (2753240847025623545719564533760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (428109132523 : Int) * (2150969411738768395093409792 : Int) = (308577350782277243741484375 : Int) * 1001623185229845529 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082F04AtanValue.hi) = N3.frac (308577350782277243741484375) (2150969411738768395093409792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2753240847025623545719564533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2753240847025623545719564533760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17710144406618122528817928166670161 : Int) * 2150969411738768395093409792 + (308577350782277243741484375 : Int) * 2753240847025623545719564533760000) * (2753240847025623545719564533760000 : Int) = (18105123415619437400807028166670161 : Int) * 2753240847025623545719564533760000 * 2150969411738768395093409792 := rfl
  have hBridge77 : ((q11EdgeS001G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F04AtanValue.hi)) = N3.frac (18105123415619437400807028166670161) (2753240847025623545719564533760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5506481694051247091439129067520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7230313228379 : Int) * 5506481694051247091439129067520000 ≤ (36210246830097231201078747289803029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5413469074425898425685751055253504 rfl
  have hInt80 : (36210246830097231201078747289803029 : Int) * 1099511627776 < ((7230313228379 : Int)+1) * 5506481694051247091439129067520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93012619625348665753378012266495 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F04AtanValue.lo))) = N3.frac (7230313228379) 1099511627776 := root129_rdn_cert (7230313228379 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2753240847025623545719564533760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7230313228608 : Int)-1) * 2753240847025623545719564533760000 < (18105123415619437400807028166670161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2593028197686356500233501525671935 rfl
  have hInt84 : (18105123415619437400807028166670161 : Int) * 1099511627776 ≤ (7230313228608 : Int) * 2753240847025623545719564533760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160212649339267045486063008088064 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F04AtanValue.hi))) = N3.frac (7230313228608) 1099511627776 := root129_rup_cert (7230313228608 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082F04.g.lo = N3.frac (7230313228379) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7230313228379 : Int) * 1099511627776 = (7230313228379 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F04AtanValue.lo))) = q11EdgeS001G012082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082F04.g.hi = N3.frac (112973644197) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7230313228608 : Int) * 17179869184 = (112973644197 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F04AtanValue.hi))) = q11EdgeS001G012082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082F04.l.lo = N3.frac (2124187726025) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124187726025 : Int) * 1099511627776 = (2124187726025 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.lo) = q11EdgeS001G012082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082F04.l.hi = N3.frac (1062093863029) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1062093863029 : Int) * 549755813888 = (1062093863029 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F04LogValue.hi) = q11EdgeS001G012082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082F04.a.lo = N3.frac (856218265045) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (856218265045 : Int) * 549755813888 = (856218265045 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G012082F04AtanValue.lo = q11EdgeS001G012082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082F04.a.hi = N3.frac (428109132523) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (428109132523 : Int) * 274877906944 = (428109132523 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G012082F04AtanValue.hi = q11EdgeS001G012082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082F04_exact : edge (q11EdgeS001G012082X + frequencyEdge 4) q11EdgeS001G012082Y = q11EdgeS001G012082F04 := by
  rw [q11EdgeS001G012082F04U_exact]
  exact q11EdgeS001G012082F04AtU_exact

end Li2Lean.P0.Q11Data
end
