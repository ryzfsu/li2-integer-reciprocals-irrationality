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
def q11EdgeS001G012082P02U : Rat := ((9526723024817772185221 : Rat) / 5008115926149227645000)
def q11EdgeS001G012082P02LogArgument : Rat := ((90971255233188906253054637803529129530818841 : Rat) / 25081225129749536167070217430032246025000000)
def q11EdgeS001G012082P02AtanArgument : Rat := ((9526723024817772185221 : Rat) / 461306450850000000000)
theorem q11EdgeS001G012082P02U_exact : q11EdgeS001G012082X - pinnedEdge 2 = q11EdgeS001G012082P02U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 32 - (16 : Int) * 5008115926149227645000) * (5008115926149227645000 : Int) = (9526723024817772185221 : Int) * 5008115926149227645000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G012082X - pinnedEdge 2) = N3.frac (9526723024817772185221) (5008115926149227645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082P02U = N3.frac (9526723024817772185221) (5008115926149227645000) := rfl
  have hInt9 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9526723024817772185221 : Int) * 5008115926149227645000 = (9526723024817772185221 : Int) * 5008115926149227645000 := rfl
  have hBridge12 : (q11EdgeS001G012082X - pinnedEdge 2) = q11EdgeS001G012082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082P02LogArgument_exact : q11EdgeS001G012082P02U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082P02LogArgument := by
  have hBridge1 : q11EdgeS001G012082P02U = N3.frac (9526723024817772185221) (5008115926149227645000) := rfl
  have hInt2 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9526723024817772185221 : Int) * (9526723024817772185221 : Int) * (25081225129749536167070217430032246025000000 : Int) = (90758451591593082787332137803529129530818841 : Int) * 5008115926149227645000 * 5008115926149227645000 := rfl
  have hBridge6 : (q11EdgeS001G012082P02U * q11EdgeS001G012082P02U) = N3.frac (90758451591593082787332137803529129530818841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02U ^ 2) = (q11EdgeS001G012082P02U * q11EdgeS001G012082P02U) := pow_two q11EdgeS001G012082P02U
  have hBridge8 : (q11EdgeS001G012082P02U ^ 2) = N3.frac (90758451591593082787332137803529129530818841) (25081225129749536167070217430032246025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((90758451591593082787332137803529129530818841 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 25081225129749536167070217430032246025000000) * (25081225129749536167070217430032246025000000 : Int) = (90971255233188906253054637803529129530818841 : Int) * 25081225129749536167070217430032246025000000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082P02U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (90971255233188906253054637803529129530818841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082P02LogArgument = N3.frac (90971255233188906253054637803529129530818841) (25081225129749536167070217430032246025000000) := rfl
  have hInt23 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90971255233188906253054637803529129530818841 : Int) * 25081225129749536167070217430032246025000000 = (90971255233188906253054637803529129530818841 : Int) * 25081225129749536167070217430032246025000000 := rfl
  have hBridge26 : ((q11EdgeS001G012082P02U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082P02AtanArgument_exact : q11EdgeS001G012082P02U / q11EdgeS001G012082Y = q11EdgeS001G012082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G012082P02U = N3.frac (9526723024817772185221) (5008115926149227645000) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9526723024817772185221 : Int) * 1001623185229845529 * (461306450850000000000 : Int) = (9526723024817772185221 : Int) * 5008115926149227645000 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082P02U / q11EdgeS001G012082Y) = N3.frac (9526723024817772185221) (461306450850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082P02AtanArgument = N3.frac (9526723024817772185221) (461306450850000000000) := rfl
  have hInt10 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9526723024817772185221 : Int) * 461306450850000000000 = (9526723024817772185221 : Int) * 461306450850000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082P02U / q11EdgeS001G012082Y) = q11EdgeS001G012082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082P02LogK : Int := 2
def q11EdgeS001G012082P02LogDown : Rat := ((498500135085 : Rat) / 549755813888)
def q11EdgeS001G012082P02LogUp : Rat := ((997000270171 : Rat) / 1099511627776)
def q11EdgeS001G012082P02LogY : Rat := ((-51255678803 : Rat) / 1048255948973)
theorem q11EdgeS001G012082P02LogK_exact : logRed q11EdgeS001G012082P02LogArgument = q11EdgeS001G012082P02LogK := by
  have hBridge1 : q11EdgeS001G012082P02LogArgument = N3.frac (90971255233188906253054637803529129530818841) (25081225129749536167070217430032246025000000) := rfl
  have hInt2 : (25081225129749536167070217430032246025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10983809812142509504030679294706782445982761 : Int) * 90971255233188906253054637803529129530818841 + (-39839001511454442817117445006074513103299652 : Int) * 25081225129749536167070217430032246025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082P02LogArgument.num = (90971255233188906253054637803529129530818841 : Int) ∧ q11EdgeS001G012082P02LogArgument.den = (25081225129749536167070217430032246025000000 : Nat) := N3.canonical hInt2 (10983809812142509504030679294706782445982761) (-39839001511454442817117445006074513103299652) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 90971255233188906253054637803529129530818841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (90971255233188906253054637803529129530818841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 90971255233188906253054637803529129530818841 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (90971255233188906253054637803529129530818841 : Int) * 1 * (100324900518998144668280869720128984100000000 : Int) = (90971255233188906253054637803529129530818841 : Int) * 25081225129749536167070217430032246025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082P02LogArgument / pow2z (2 : Int)) = N3.frac (90971255233188906253054637803529129530818841) (100324900518998144668280869720128984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (90971255233188906253054637803529129530818841 : Int) * 3 ≤ (4 : Int) * 100324900518998144668280869720128984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128385836376425859913959565469928547807543477 rfl
  have hBridge42 : (q11EdgeS001G012082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (100324900518998144668280869720128984100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100324900518998144668280869720128984099999999 rfl
  have hInt45 : (2 : Int) * 100324900518998144668280869720128984100000000 ≤ (90971255233188906253054637803529129530818841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72263964661570429422602173970329420392456523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G012082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G012082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 90971255233188906253054637803529129530818841 : Int) - (Nat.log2 25081225129749536167070217430032246025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G012082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G012082P02LogDown_exact : rdn (q11EdgeS001G012082P02LogArgument / pow2z q11EdgeS001G012082P02LogK) = q11EdgeS001G012082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G012082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P02LogArgument = N3.frac (90971255233188906253054637803529129530818841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100324900518998144668280869720128984100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90971255233188906253054637803529129530818841 : Int) * 1 * (100324900518998144668280869720128984100000000 : Int) = (90971255233188906253054637803529129530818841 : Int) * 25081225129749536167070217430032246025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P02LogArgument / pow2z q11EdgeS001G012082P02LogK) = N3.frac (90971255233188906253054637803529129530818841) (100324900518998144668280869720128984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100324900518998144668280869720128984100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (997000270170 : Int) * 100324900518998144668280869720128984100000000 ≤ (90971255233188906253054637803529129530818841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49969321596397643213249052915340729079727616 rfl
  have hInt18 : (90971255233188906253054637803529129530818841 : Int) * 1099511627776 < ((997000270170 : Int)+1) * 100324900518998144668280869720128984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50355578922600501455031816804788255020272383 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082P02LogArgument / pow2z q11EdgeS001G012082P02LogK)) = N3.frac (997000270170) 1099511627776 := root129_rdn_cert (997000270170 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P02LogDown = N3.frac (498500135085) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997000270170 : Int) * 549755813888 = (498500135085 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082P02LogArgument / pow2z q11EdgeS001G012082P02LogK)) = q11EdgeS001G012082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P02LogUp_exact : rup (q11EdgeS001G012082P02LogArgument / pow2z q11EdgeS001G012082P02LogK) = q11EdgeS001G012082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G012082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G012082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P02LogArgument = N3.frac (90971255233188906253054637803529129530818841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100324900518998144668280869720128984100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90971255233188906253054637803529129530818841 : Int) * 1 * (100324900518998144668280869720128984100000000 : Int) = (90971255233188906253054637803529129530818841 : Int) * 25081225129749536167070217430032246025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P02LogArgument / pow2z q11EdgeS001G012082P02LogK) = N3.frac (90971255233188906253054637803529129530818841) (100324900518998144668280869720128984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100324900518998144668280869720128984100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((997000270171 : Int)-1) * 100324900518998144668280869720128984100000000 < (90971255233188906253054637803529129530818841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49969321596397643213249052915340729079727615 rfl
  have hInt18 : (90971255233188906253054637803529129530818841 : Int) * 1099511627776 ≤ (997000270171 : Int) * 100324900518998144668280869720128984100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50355578922600501455031816804788255020272384 rfl
  have hBridge19 : (rup (q11EdgeS001G012082P02LogArgument / pow2z q11EdgeS001G012082P02LogK)) = N3.frac (997000270171) 1099511627776 := root129_rup_cert (997000270171 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082P02LogUp = N3.frac (997000270171) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (997000270171 : Int) * 1099511627776 = (997000270171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082P02LogArgument / pow2z q11EdgeS001G012082P02LogK)) = q11EdgeS001G012082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082P02LogY_exact : logCoordinate q11EdgeS001G012082P02LogDown = q11EdgeS001G012082P02LogY := by
  have hBridge1 : q11EdgeS001G012082P02LogDown = N3.frac (498500135085) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((498500135085 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-51255678803 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082P02LogDown - (1 : Rat)) = N3.frac (-51255678803) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((498500135085 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1048255948973 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082P02LogDown + (1 : Rat)) = N3.frac (1048255948973) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-51255678803 : Int) * 549755813888 * (1048255948973 : Int) = (-51255678803 : Int) * 549755813888 * (1048255948973 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082P02LogDown - (1 : Rat)) / (q11EdgeS001G012082P02LogDown + (1 : Rat))) = N3.frac (-51255678803) (1048255948973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082P02LogDown = ((q11EdgeS001G012082P02LogDown - (1 : Rat)) / (q11EdgeS001G012082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082P02LogDown = N3.frac (-51255678803) (1048255948973) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt23 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-51255678803 : Int) * 1048255948973 = (-51255678803 : Int) * 1048255948973 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082P02LogDown = q11EdgeS001G012082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082P02LogH0 : Rat := ((793642696763814334490577626444791706033832678752356123142530143914576378610400910208624534350582770125885375888846110000596 : Rat) / 793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255)
def q11EdgeS001G012082P02LogH1 : Rat := ((240905238374207473354759113709722627348256506786672136287569831383049819451828039352688354068581349 : Rat) / 721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095)
def q11EdgeS001G012082P02LogH2 : Rat := ((131577496010262971277526413037141176753512600380368816877744377572949436576 : Rat) / 656763809759925647046286381337601543065093734719315423751519061284901432055)
def q11EdgeS001G012082P02LogH3 : Rat := ((119760320937230725674254954415453397866689690350559 : Rat) / 836763210627594580819624165234176224990012719364613)
def q11EdgeS001G012082P02LogH4 : Rat := ((12110890181616139308917300 : Rat) / 108785212921171193195718171)
def q11EdgeS001G012082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P02LogP1 : Rat := ((2627144609556303512809 : Rat) / 1098840534557284779754729)
def q11EdgeS001G012082P02LogP2 : Rat := ((6901888799520742430597327191725633227070481 : Rat) / 1207450520386139366262083932516848809509397863441)
def q11EdgeS001G012082P02LogP3 : Rat := ((18132259955417945244411805751352096740532791824936168332529291129 : Rat) / 1326795575272577064739972487550710188010290373170334189397008204615962489)
def q11EdgeS001G012082P02LogP4 : Rat := ((47636069000949875099078627526842959029205316848766317510388754729726462239949341571361 : Rat) / 1457936759180758757320351011379511810757380345124572363460341294709314499336737166816255684360481)
def q11EdgeS001G012082P02LogP5 : Rat := ((125146841896297592767408083849611720015661843763008281534868695111412438925682921462068553313203740251063049 : Rat) / 1602040007808900321155443431857024156524635685931053490059201463636661868213837039221056917443405878377244246820400464649)
def q11EdgeS001G012082P02LogP6 : Rat := ((328778851090853185662436424136287065713926027924396740639111772192017748610194384162419377123858689174924532003036802755238094641 : Rat) / 1760386498562888711761266300430308883861200193832448095118498947967969963323655025340954601487388081332928877808464362568862781357929299855075121)
theorem q11EdgeS001G012082P02LogH6_exact : hsum (q11EdgeS001G012082P02LogY ^ 2) 6 0 = q11EdgeS001G012082P02LogH6 := by
  have hBridge1 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt2 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge6 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge8 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082P02LogH5_exact : hsum (q11EdgeS001G012082P02LogY ^ 2) 5 1 = q11EdgeS001G012082P02LogH5 := by
  have hBridge1 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt2 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge6 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge8 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2627144609556303512809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1098840534557284779754729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH6)) = q11EdgeS001G012082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P02LogY ^ 2) 5 0 q11EdgeS001G012082P02LogH6 q11EdgeS001G012082P02LogH5 q11EdgeS001G012082P02LogH6_exact hBridge32
theorem q11EdgeS001G012082P02LogH4_exact : hsum (q11EdgeS001G012082P02LogY ^ 2) 4 2 = q11EdgeS001G012082P02LogH4 := by
  have hBridge1 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt2 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge6 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge8 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P02LogH4 = N3.frac (12110890181616139308917300) (108785212921171193195718171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12087245880130132577302019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2627144609556303512809 : Int) * (1 : Int) * (12087245880130132577302019 : Int) = (2627144609556303512809 : Int) * 1098840534557284779754729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH5) = N3.frac (2627144609556303512809) (12087245880130132577302019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12087245880130132577302019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108785212921171193195718171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12087245880130132577302019 + (2627144609556303512809 : Int) * 9) * (108785212921171193195718171 : Int) = (12110890181616139308917300 : Int) * 9 * 12087245880130132577302019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH5)) = N3.frac (12110890181616139308917300) (108785212921171193195718171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108785212921171193195718171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108785212921171193195718171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12110890181616139308917300 : Int) * 108785212921171193195718171 = (12110890181616139308917300 : Int) * 108785212921171193195718171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH5)) = q11EdgeS001G012082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P02LogY ^ 2) 4 1 q11EdgeS001G012082P02LogH5 q11EdgeS001G012082P02LogH4 q11EdgeS001G012082P02LogH5_exact hBridge32
theorem q11EdgeS001G012082P02LogH3_exact : hsum (q11EdgeS001G012082P02LogY ^ 2) 3 3 = q11EdgeS001G012082P02LogH3 := by
  have hBridge1 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt2 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge6 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge8 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P02LogH3 = N3.frac (119760320937230725674254954415453397866689690350559) (836763210627594580819624165234176224990012719364613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P02LogH4 = N3.frac (12110890181616139308917300) (108785212921171193195718171) := rfl
  have hInt19 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108785212921171193195718171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119537601518227797259946309319168032141430388480659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2627144609556303512809 : Int) * (12110890181616139308917300 : Int) * (119537601518227797259946309319168032141430388480659 : Int) = (31817059857561202044092156612195103608471695700 : Int) * 1098840534557284779754729 * 108785212921171193195718171 := rfl
  have hBridge23 : ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH4) = N3.frac (31817059857561202044092156612195103608471695700) (119537601518227797259946309319168032141430388480659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119537601518227797259946309319168032141430388480659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (836763210627594580819624165234176224990012719364613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119537601518227797259946309319168032141430388480659 + (31817059857561202044092156612195103608471695700 : Int) * 7) * (836763210627594580819624165234176224990012719364613 : Int) = (119760320937230725674254954415453397866689690350559 : Int) * 7 * 119537601518227797259946309319168032141430388480659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH4)) = N3.frac (119760320937230725674254954415453397866689690350559) (836763210627594580819624165234176224990012719364613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (836763210627594580819624165234176224990012719364613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (836763210627594580819624165234176224990012719364613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119760320937230725674254954415453397866689690350559 : Int) * 836763210627594580819624165234176224990012719364613 = (119760320937230725674254954415453397866689690350559 : Int) * 836763210627594580819624165234176224990012719364613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH4)) = q11EdgeS001G012082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P02LogY ^ 2) 3 2 q11EdgeS001G012082P02LogH4 q11EdgeS001G012082P02LogH3 q11EdgeS001G012082P02LogH4_exact hBridge32
theorem q11EdgeS001G012082P02LogH2_exact : hsum (q11EdgeS001G012082P02LogY ^ 2) 2 4 = q11EdgeS001G012082P02LogH2 := by
  have hBridge1 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt2 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge6 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge8 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P02LogH2 = N3.frac (131577496010262971277526413037141176753512600380368816877744377572949436576) (656763809759925647046286381337601543065093734719315423751519061284901432055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P02LogH3 = N3.frac (119760320937230725674254954415453397866689690350559) (836763210627594580819624165234176224990012719364613) := rfl
  have hInt19 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (836763210627594580819624165234176224990012719364613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131352761951985129409257276267520308613018746943863084750303812256980286411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2627144609556303512809 : Int) * (119760320937230725674254954415453397866689690350559 : Int) * (131352761951985129409257276267520308613018746943863084750303812256980286411 : Int) = (44946811655568373653827353924173628098770687301146425488113063193830033 : Int) * 1098840534557284779754729 * 836763210627594580819624165234176224990012719364613 := rfl
  have hBridge23 : ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH3) = N3.frac (44946811655568373653827353924173628098770687301146425488113063193830033) (131352761951985129409257276267520308613018746943863084750303812256980286411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131352761951985129409257276267520308613018746943863084750303812256980286411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (656763809759925647046286381337601543065093734719315423751519061284901432055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131352761951985129409257276267520308613018746943863084750303812256980286411 + (44946811655568373653827353924173628098770687301146425488113063193830033 : Int) * 5) * (656763809759925647046286381337601543065093734719315423751519061284901432055 : Int) = (131577496010262971277526413037141176753512600380368816877744377572949436576 : Int) * 5 * 131352761951985129409257276267520308613018746943863084750303812256980286411 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH3)) = N3.frac (131577496010262971277526413037141176753512600380368816877744377572949436576) (656763809759925647046286381337601543065093734719315423751519061284901432055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (656763809759925647046286381337601543065093734719315423751519061284901432055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (656763809759925647046286381337601543065093734719315423751519061284901432055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (131577496010262971277526413037141176753512600380368816877744377572949436576 : Int) * 656763809759925647046286381337601543065093734719315423751519061284901432055 = (131577496010262971277526413037141176753512600380368816877744377572949436576 : Int) * 656763809759925647046286381337601543065093734719315423751519061284901432055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH3)) = q11EdgeS001G012082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P02LogY ^ 2) 2 3 q11EdgeS001G012082P02LogH3 q11EdgeS001G012082P02LogH2 q11EdgeS001G012082P02LogH3_exact hBridge32
theorem q11EdgeS001G012082P02LogH1_exact : hsum (q11EdgeS001G012082P02LogY ^ 2) 1 5 = q11EdgeS001G012082P02LogH1 := by
  have hBridge1 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt2 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge6 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge8 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P02LogH1 = N3.frac (240905238374207473354759113709722627348256506786672136287569831383049819451828039352688354068581349) (721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P02LogH2 = N3.frac (131577496010262971277526413037141176753512600380368816877744377572949436576) (656763809759925647046286381337601543065093734719315423751519061284901432055) := rfl
  have hInt19 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (656763809759925647046286381337601543065093734719315423751519061284901432055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2627144609556303512809 : Int) * (131577496010262971277526413037141176753512600380368816877744377572949436576 : Int) * (721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095 : Int) = (345673109382278396901196832103178573288749841117696316613517756012927061266406828006166149101984 : Int) * 1098840534557284779754729 * 656763809759925647046286381337601543065093734719315423751519061284901432055 := rfl
  have hBridge23 : ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH2) = N3.frac (345673109382278396901196832103178573288749841117696316613517756012927061266406828006166149101984) (721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095 + (345673109382278396901196832103178573288749841117696316613517756012927061266406828006166149101984 : Int) * 3) * (721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095 : Int) = (240905238374207473354759113709722627348256506786672136287569831383049819451828039352688354068581349 : Int) * 3 * 721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH2)) = N3.frac (240905238374207473354759113709722627348256506786672136287569831383049819451828039352688354068581349) (721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (240905238374207473354759113709722627348256506786672136287569831383049819451828039352688354068581349 : Int) * 721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095 = (240905238374207473354759113709722627348256506786672136287569831383049819451828039352688354068581349 : Int) * 721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH2)) = q11EdgeS001G012082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P02LogY ^ 2) 1 4 q11EdgeS001G012082P02LogH2 q11EdgeS001G012082P02LogH1 q11EdgeS001G012082P02LogH2_exact hBridge32
theorem q11EdgeS001G012082P02LogH0_exact : hsum (q11EdgeS001G012082P02LogY ^ 2) 0 6 = q11EdgeS001G012082P02LogH0 := by
  have hBridge1 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt2 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge6 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge8 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082P02LogH0 = N3.frac (793642696763814334490577626444791706033832678752356123142530143914576378610400910208624534350582770125885375888846110000596) (793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082P02LogH1 = N3.frac (240905238374207473354759113709722627348256506786672136287569831383049819451828039352688354068581349) (721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095) := rfl
  have hInt19 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2627144609556303512809 : Int) * (240905238374207473354759113709722627348256506786672136287569831383049819451828039352688354068581349 : Int) * (793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255 : Int) = (632892898408675518633127675564748554138014216484645563225419414428753844551575794201360216096860329149473712747879999341 : Int) * 1098840534557284779754729 * 721678695794475584873573750632858346324903270836663319912868940881110677171684897574046563758438095 := rfl
  have hBridge23 : ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH1) = N3.frac (632892898408675518633127675564748554138014216484645563225419414428753844551575794201360216096860329149473712747879999341) (793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255 + (632892898408675518633127675564748554138014216484645563225419414428753844551575794201360216096860329149473712747879999341 : Int) * 1) * (793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255 : Int) = (793642696763814334490577626444791706033832678752356123142530143914576378610400910208624534350582770125885375888846110000596 : Int) * 1 * 793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH1)) = N3.frac (793642696763814334490577626444791706033832678752356123142530143914576378610400910208624534350582770125885375888846110000596) (793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (793642696763814334490577626444791706033832678752356123142530143914576378610400910208624534350582770125885375888846110000596 : Int) * 793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255 = (793642696763814334490577626444791706033832678752356123142530143914576378610400910208624534350582770125885375888846110000596 : Int) * 793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082P02LogY ^ 2) * q11EdgeS001G012082P02LogH1)) = q11EdgeS001G012082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082P02LogY ^ 2) 0 5 q11EdgeS001G012082P02LogH1 q11EdgeS001G012082P02LogH0 q11EdgeS001G012082P02LogH1_exact hBridge32
theorem q11EdgeS001G012082P02LogP0_exact : (q11EdgeS001G012082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P02LogP0 := by
  have hBridge1 : q11EdgeS001G012082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082P02LogP1_exact : (q11EdgeS001G012082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P02LogP1 := by
  have hBridge1 : q11EdgeS001G012082P02LogP1 = N3.frac (2627144609556303512809) (1098840534557284779754729) := rfl
  have hBridge2 : q11EdgeS001G012082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt4 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge8 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge10 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2627144609556303512809 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1 * 1098840534557284779754729 := rfl
  have hBridge15 : (q11EdgeS001G012082P02LogP0 * (q11EdgeS001G012082P02LogY ^ 2)) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2627144609556303512809 : Int) * 1098840534557284779754729 = (2627144609556303512809 : Int) * 1098840534557284779754729 := rfl
  have hBridge19 : (q11EdgeS001G012082P02LogP0 * (q11EdgeS001G012082P02LogY ^ 2)) = q11EdgeS001G012082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P02LogY ^ 2) 0 q11EdgeS001G012082P02LogP0 q11EdgeS001G012082P02LogP1 q11EdgeS001G012082P02LogP0_exact hBridge19
theorem q11EdgeS001G012082P02LogP2_exact : (q11EdgeS001G012082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P02LogP2 := by
  have hBridge1 : q11EdgeS001G012082P02LogP2 = N3.frac (6901888799520742430597327191725633227070481) (1207450520386139366262083932516848809509397863441) := rfl
  have hBridge2 : q11EdgeS001G012082P02LogP1 = N3.frac (2627144609556303512809) (1098840534557284779754729) := rfl
  have hBridge3 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt4 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge8 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge10 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge9.trans hBridge8
  have hInt11 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1207450520386139366262083932516848809509397863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2627144609556303512809 : Int) * (2627144609556303512809 : Int) * (1207450520386139366262083932516848809509397863441 : Int) = (6901888799520742430597327191725633227070481 : Int) * 1098840534557284779754729 * 1098840534557284779754729 := rfl
  have hBridge15 : (q11EdgeS001G012082P02LogP1 * (q11EdgeS001G012082P02LogY ^ 2)) = N3.frac (6901888799520742430597327191725633227070481) (1207450520386139366262083932516848809509397863441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1207450520386139366262083932516848809509397863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1207450520386139366262083932516848809509397863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6901888799520742430597327191725633227070481 : Int) * 1207450520386139366262083932516848809509397863441 = (6901888799520742430597327191725633227070481 : Int) * 1207450520386139366262083932516848809509397863441 := rfl
  have hBridge19 : (q11EdgeS001G012082P02LogP1 * (q11EdgeS001G012082P02LogY ^ 2)) = q11EdgeS001G012082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P02LogY ^ 2) 1 q11EdgeS001G012082P02LogP1 q11EdgeS001G012082P02LogP2 q11EdgeS001G012082P02LogP1_exact hBridge19
theorem q11EdgeS001G012082P02LogP3_exact : (q11EdgeS001G012082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P02LogP3 := by
  have hBridge1 : q11EdgeS001G012082P02LogP3 = N3.frac (18132259955417945244411805751352096740532791824936168332529291129) (1326795575272577064739972487550710188010290373170334189397008204615962489) := rfl
  have hBridge2 : q11EdgeS001G012082P02LogP2 = N3.frac (6901888799520742430597327191725633227070481) (1207450520386139366262083932516848809509397863441) := rfl
  have hBridge3 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt4 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge8 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge10 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge9.trans hBridge8
  have hInt11 : (1207450520386139366262083932516848809509397863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1326795575272577064739972487550710188010290373170334189397008204615962489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6901888799520742430597327191725633227070481 : Int) * (2627144609556303512809 : Int) * (1326795575272577064739972487550710188010290373170334189397008204615962489 : Int) = (18132259955417945244411805751352096740532791824936168332529291129 : Int) * 1207450520386139366262083932516848809509397863441 * 1098840534557284779754729 := rfl
  have hBridge15 : (q11EdgeS001G012082P02LogP2 * (q11EdgeS001G012082P02LogY ^ 2)) = N3.frac (18132259955417945244411805751352096740532791824936168332529291129) (1326795575272577064739972487550710188010290373170334189397008204615962489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1326795575272577064739972487550710188010290373170334189397008204615962489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1326795575272577064739972487550710188010290373170334189397008204615962489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18132259955417945244411805751352096740532791824936168332529291129 : Int) * 1326795575272577064739972487550710188010290373170334189397008204615962489 = (18132259955417945244411805751352096740532791824936168332529291129 : Int) * 1326795575272577064739972487550710188010290373170334189397008204615962489 := rfl
  have hBridge19 : (q11EdgeS001G012082P02LogP2 * (q11EdgeS001G012082P02LogY ^ 2)) = q11EdgeS001G012082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P02LogY ^ 2) 2 q11EdgeS001G012082P02LogP2 q11EdgeS001G012082P02LogP3 q11EdgeS001G012082P02LogP2_exact hBridge19
theorem q11EdgeS001G012082P02LogP4_exact : (q11EdgeS001G012082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P02LogP4 := by
  have hBridge1 : q11EdgeS001G012082P02LogP4 = N3.frac (47636069000949875099078627526842959029205316848766317510388754729726462239949341571361) (1457936759180758757320351011379511810757380345124572363460341294709314499336737166816255684360481) := rfl
  have hBridge2 : q11EdgeS001G012082P02LogP3 = N3.frac (18132259955417945244411805751352096740532791824936168332529291129) (1326795575272577064739972487550710188010290373170334189397008204615962489) := rfl
  have hBridge3 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt4 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge8 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge10 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge9.trans hBridge8
  have hInt11 : (1326795575272577064739972487550710188010290373170334189397008204615962489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1457936759180758757320351011379511810757380345124572363460341294709314499336737166816255684360481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18132259955417945244411805751352096740532791824936168332529291129 : Int) * (2627144609556303512809 : Int) * (1457936759180758757320351011379511810757380345124572363460341294709314499336737166816255684360481 : Int) = (47636069000949875099078627526842959029205316848766317510388754729726462239949341571361 : Int) * 1326795575272577064739972487550710188010290373170334189397008204615962489 * 1098840534557284779754729 := rfl
  have hBridge15 : (q11EdgeS001G012082P02LogP3 * (q11EdgeS001G012082P02LogY ^ 2)) = N3.frac (47636069000949875099078627526842959029205316848766317510388754729726462239949341571361) (1457936759180758757320351011379511810757380345124572363460341294709314499336737166816255684360481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1457936759180758757320351011379511810757380345124572363460341294709314499336737166816255684360481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1457936759180758757320351011379511810757380345124572363460341294709314499336737166816255684360481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47636069000949875099078627526842959029205316848766317510388754729726462239949341571361 : Int) * 1457936759180758757320351011379511810757380345124572363460341294709314499336737166816255684360481 = (47636069000949875099078627526842959029205316848766317510388754729726462239949341571361 : Int) * 1457936759180758757320351011379511810757380345124572363460341294709314499336737166816255684360481 := rfl
  have hBridge19 : (q11EdgeS001G012082P02LogP3 * (q11EdgeS001G012082P02LogY ^ 2)) = q11EdgeS001G012082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P02LogY ^ 2) 3 q11EdgeS001G012082P02LogP3 q11EdgeS001G012082P02LogP4 q11EdgeS001G012082P02LogP3_exact hBridge19
theorem q11EdgeS001G012082P02LogP5_exact : (q11EdgeS001G012082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P02LogP5 := by
  have hBridge1 : q11EdgeS001G012082P02LogP5 = N3.frac (125146841896297592767408083849611720015661843763008281534868695111412438925682921462068553313203740251063049) (1602040007808900321155443431857024156524635685931053490059201463636661868213837039221056917443405878377244246820400464649) := rfl
  have hBridge2 : q11EdgeS001G012082P02LogP4 = N3.frac (47636069000949875099078627526842959029205316848766317510388754729726462239949341571361) (1457936759180758757320351011379511810757380345124572363460341294709314499336737166816255684360481) := rfl
  have hBridge3 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt4 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge8 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge10 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge9.trans hBridge8
  have hInt11 : (1457936759180758757320351011379511810757380345124572363460341294709314499336737166816255684360481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1602040007808900321155443431857024156524635685931053490059201463636661868213837039221056917443405878377244246820400464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47636069000949875099078627526842959029205316848766317510388754729726462239949341571361 : Int) * (2627144609556303512809 : Int) * (1602040007808900321155443431857024156524635685931053490059201463636661868213837039221056917443405878377244246820400464649 : Int) = (125146841896297592767408083849611720015661843763008281534868695111412438925682921462068553313203740251063049 : Int) * 1457936759180758757320351011379511810757380345124572363460341294709314499336737166816255684360481 * 1098840534557284779754729 := rfl
  have hBridge15 : (q11EdgeS001G012082P02LogP4 * (q11EdgeS001G012082P02LogY ^ 2)) = N3.frac (125146841896297592767408083849611720015661843763008281534868695111412438925682921462068553313203740251063049) (1602040007808900321155443431857024156524635685931053490059201463636661868213837039221056917443405878377244246820400464649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1602040007808900321155443431857024156524635685931053490059201463636661868213837039221056917443405878377244246820400464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1602040007808900321155443431857024156524635685931053490059201463636661868213837039221056917443405878377244246820400464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (125146841896297592767408083849611720015661843763008281534868695111412438925682921462068553313203740251063049 : Int) * 1602040007808900321155443431857024156524635685931053490059201463636661868213837039221056917443405878377244246820400464649 = (125146841896297592767408083849611720015661843763008281534868695111412438925682921462068553313203740251063049 : Int) * 1602040007808900321155443431857024156524635685931053490059201463636661868213837039221056917443405878377244246820400464649 := rfl
  have hBridge19 : (q11EdgeS001G012082P02LogP4 * (q11EdgeS001G012082P02LogY ^ 2)) = q11EdgeS001G012082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P02LogY ^ 2) 4 q11EdgeS001G012082P02LogP4 q11EdgeS001G012082P02LogP5 q11EdgeS001G012082P02LogP4_exact hBridge19
theorem q11EdgeS001G012082P02LogP6_exact : (q11EdgeS001G012082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P02LogP6 := by
  have hBridge1 : q11EdgeS001G012082P02LogP6 = N3.frac (328778851090853185662436424136287065713926027924396740639111772192017748610194384162419377123858689174924532003036802755238094641) (1760386498562888711761266300430308883861200193832448095118498947967969963323655025340954601487388081332928877808464362568862781357929299855075121) := rfl
  have hBridge2 : q11EdgeS001G012082P02LogP5 = N3.frac (125146841896297592767408083849611720015661843763008281534868695111412438925682921462068553313203740251063049) (1602040007808900321155443431857024156524635685931053490059201463636661868213837039221056917443405878377244246820400464649) := rfl
  have hBridge3 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hInt4 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge8 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge10 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge9.trans hBridge8
  have hInt11 : (1602040007808900321155443431857024156524635685931053490059201463636661868213837039221056917443405878377244246820400464649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1760386498562888711761266300430308883861200193832448095118498947967969963323655025340954601487388081332928877808464362568862781357929299855075121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (125146841896297592767408083849611720015661843763008281534868695111412438925682921462068553313203740251063049 : Int) * (2627144609556303512809 : Int) * (1760386498562888711761266300430308883861200193832448095118498947967969963323655025340954601487388081332928877808464362568862781357929299855075121 : Int) = (328778851090853185662436424136287065713926027924396740639111772192017748610194384162419377123858689174924532003036802755238094641 : Int) * 1602040007808900321155443431857024156524635685931053490059201463636661868213837039221056917443405878377244246820400464649 * 1098840534557284779754729 := rfl
  have hBridge15 : (q11EdgeS001G012082P02LogP5 * (q11EdgeS001G012082P02LogY ^ 2)) = N3.frac (328778851090853185662436424136287065713926027924396740639111772192017748610194384162419377123858689174924532003036802755238094641) (1760386498562888711761266300430308883861200193832448095118498947967969963323655025340954601487388081332928877808464362568862781357929299855075121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1760386498562888711761266300430308883861200193832448095118498947967969963323655025340954601487388081332928877808464362568862781357929299855075121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1760386498562888711761266300430308883861200193832448095118498947967969963323655025340954601487388081332928877808464362568862781357929299855075121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (328778851090853185662436424136287065713926027924396740639111772192017748610194384162419377123858689174924532003036802755238094641 : Int) * 1760386498562888711761266300430308883861200193832448095118498947967969963323655025340954601487388081332928877808464362568862781357929299855075121 = (328778851090853185662436424136287065713926027924396740639111772192017748610194384162419377123858689174924532003036802755238094641 : Int) * 1760386498562888711761266300430308883861200193832448095118498947967969963323655025340954601487388081332928877808464362568862781357929299855075121 := rfl
  have hBridge19 : (q11EdgeS001G012082P02LogP5 * (q11EdgeS001G012082P02LogY ^ 2)) = q11EdgeS001G012082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P02LogY ^ 2) 5 q11EdgeS001G012082P02LogP5 q11EdgeS001G012082P02LogP6 q11EdgeS001G012082P02LogP5_exact hBridge19
def q11EdgeS001G012082P02LogPositive : QI := ⟨((354159296943 : Rat) / 274877906944), ((708318593887 : Rat) / 549755813888)⟩
theorem q11EdgeS001G012082P02LogPositive_exact : logPos q11EdgeS001G012082P02LogArgument q11EdgeS001G012082P02LogK = q11EdgeS001G012082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082P02LogArgument q11EdgeS001G012082P02LogK q11EdgeS001G012082P02LogDown q11EdgeS001G012082P02LogUp q11EdgeS001G012082P02LogY q11EdgeS001G012082P02LogH0 q11EdgeS001G012082P02LogP6 q11EdgeS001G012082P02LogPositive
    q11EdgeS001G012082P02LogDown_exact q11EdgeS001G012082P02LogUp_exact q11EdgeS001G012082P02LogY_exact q11EdgeS001G012082P02LogH0_exact q11EdgeS001G012082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P02LogDown = N3.frac (498500135085) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G012082P02LogUp = N3.frac (997000270171) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P02LogY = N3.frac (-51255678803) (1048255948973) := rfl
  have hBridge7 : q11EdgeS001G012082P02LogH0 = N3.frac (793642696763814334490577626444791706033832678752356123142530143914576378610400910208624534350582770125885375888846110000596) (793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255) := rfl
  have hBridge8 : q11EdgeS001G012082P02LogP6 = N3.frac (328778851090853185662436424136287065713926027924396740639111772192017748610194384162419377123858689174924532003036802755238094641) (1760386498562888711761266300430308883861200193832448095118498947967969963323655025340954601487388081332928877808464362568862781357929299855075121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (498500135085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498500135084 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1048255948973 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1048255948972 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-51255678803 : Int) * 1 < (0 : Int) * 1048255948973 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51255678802 rfl
  have hBridge16 : q11EdgeS001G012082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G012082P02LogY) = N3.frac (51255678803) (1048255948973) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-51255678803) (1048255948973))
  have hInt18 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-51255678803 : Int) * (793642696763814334490577626444791706033832678752356123142530143914576378610400910208624534350582770125885375888846110000596 : Int) * (831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115 : Int) = (-40678695149672795081776251450992362496708524833175848227263840045230891931865628528712102853098910661438364702553616844486554714566588 : Int) * 1048255948973 * 793009803865405658971944498769226957479694664535871477579304724500147624765849334414423174134485909796735902176098230001255 := rfl
  have hBridge22 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogH0) = N3.frac (-40678695149672795081776251450992362496708524833175848227263840045230891931865628528712102853098910661438364702553616844486554714566588) (831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-40678695149672795081776251450992362496708524833175848227263840045230891931865628528712102853098910661438364702553616844486554714566588 : Int) * (831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115 : Int) = (-81357390299345590163552502901984724993417049666351696454527680090461783863731257057424205706197821322876729405107233688973109429133176 : Int) * 1 * 831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogH0)) = N3.frac (-81357390299345590163552502901984724993417049666351696454527680090461783863731257057424205706197821322876729405107233688973109429133176) (831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1760386498562888711761266300430308883861200193832448095118498947967969963323655025340954601487388081332928877808464362568862781357929299855075121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1845335619610297607267495671981738357303434853600564419708208283589466503912198003727662728663873030488779067560627770916474794933776391797823242334057800733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51255678803 : Int) * (328778851090853185662436424136287065713926027924396740639111772192017748610194384162419377123858689174924532003036802755238094641 : Int) * (1845335619610297607267495671981738357303434853600564419708208283589466503912198003727662728663873030488779067560627770916474794933776391797823242334057800733 : Int) = (16851783188732137055543166137937406537236346371394488105738409934690168963239323006023357777243826920310544894112748582610549204708811594723 : Int) * 1048255948973 * 1760386498562888711761266300430308883861200193832448095118498947967969963323655025340954601487388081332928877808464362568862781357929299855075121 := rfl
  have hBridge32 : ((-q11EdgeS001G012082P02LogY) * q11EdgeS001G012082P02LogP6) = N3.frac (16851783188732137055543166137937406537236346371394488105738409934690168963239323006023357777243826920310544894112748582610549204708811594723) (1845335619610297607267495671981738357303434853600564419708208283589466503912198003727662728663873030488779067560627770916474794933776391797823242334057800733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1048255948973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-51255678803 : Int) * (-51255678803 : Int) * (1098840534557284779754729 : Int) = (2627144609556303512809 : Int) * 1048255948973 * 1048255948973 := rfl
  have hBridge37 : (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) = N3.frac (2627144609556303512809) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G012082P02LogY ^ 2) = (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogY) := pow_two q11EdgeS001G012082P02LogY
  have hBridge39 : (q11EdgeS001G012082P02LogY ^ 2) = N3.frac (2627144609556303512809) (1098840534557284779754729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1098840534557284779754729 - (2627144609556303512809 : Int) * 1) * (1098840534557284779754729 : Int) = (1096213389947728476241920 : Int) * 1 * 1098840534557284779754729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G012082P02LogY ^ 2)) = N3.frac (1096213389947728476241920) (1098840534557284779754729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1845335619610297607267495671981738357303434853600564419708208283589466503912198003727662728663873030488779067560627770916474794933776391797823242334057800733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1098840534557284779754729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1840923729646814738878225339566716227573591699544123818580463515093563683070603336290448068532601417013156600203361687385660508514679558444896824766328995840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1096213389947728476241920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16851783188732137055543166137937406537236346371394488105738409934690168963239323006023357777243826920310544894112748582610549204708811594723 : Int) * 1098840534557284779754729 * (1840923729646814738878225339566716227573591699544123818580463515093563683070603336290448068532601417013156600203361687385660508514679558444896824766328995840 : Int) = (16851783188732137055543166137937406537236346371394488105738409934690168963239323006023357777243826920310544894112748582610549204708811594723 : Int) * 1845335619610297607267495671981738357303434853600564419708208283589466503912198003727662728663873030488779067560627770916474794933776391797823242334057800733 * (1096213389947728476241920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G012082P02LogY) * q11EdgeS001G012082P02LogP6) / ((1 : Rat) - (q11EdgeS001G012082P02LogY ^ 2))) = N3.frac (16851783188732137055543166137937406537236346371394488105738409934690168963239323006023357777243826920310544894112748582610549204708811594723) (1840923729646814738878225339566716227573591699544123818580463515093563683070603336290448068532601417013156600203361687385660508514679558444896824766328995840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1840923729646814738878225339566716227573591699544123818580463515093563683070603336290448068532601417013156600203361687385660508514679558444896824766328995840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (920461864823407369439112669783358113786795849772061909290231757546781841535301668145224034266300708506578300101680843692830254257339779222448412383164497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16851783188732137055543166137937406537236346371394488105738409934690168963239323006023357777243826920310544894112748582610549204708811594723 : Int) * (920461864823407369439112669783358113786795849772061909290231757546781841535301668145224034266300708506578300101680843692830254257339779222448412383164497920 : Int) = (16851783188732137055543166137937406537236346371394488105738409934690168963239323006023357777243826920310544894112748582610549204708811594723 : Int) * 1 * 1840923729646814738878225339566716227573591699544123818580463515093563683070603336290448068532601417013156600203361687385660508514679558444896824766328995840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G012082P02LogY) * q11EdgeS001G012082P02LogP6) / ((1 : Rat) - (q11EdgeS001G012082P02LogY ^ 2)))) = N3.frac (16851783188732137055543166137937406537236346371394488105738409934690168963239323006023357777243826920310544894112748582610549204708811594723) (920461864823407369439112669783358113786795849772061909290231757546781841535301668145224034266300708506578300101680843692830254257339779222448412383164497920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G012082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G012082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G012082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G012082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((997000270171 : Int) * 549755813888 - (498500135085 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G012082P02LogUp - q11EdgeS001G012082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (997000270170 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (498500135085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (997000270170 : Int) = (1 : Int) * 1099511627776 * (498500135085 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G012082P02LogUp - q11EdgeS001G012082P02LogDown) / q11EdgeS001G012082P02LogDown) = N3.frac (1) (997000270170) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (920461864823407369439112669783358113786795849772061909290231757546781841535301668145224034266300708506578300101680843692830254257339779222448412383164497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (30375241539172443191490718102850817754964263042478043006577647999043800770664955048792393130787923380717083903355467841863398390492212714340797608644428431360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-81357390299345590163552502901984724993417049666351696454527680090461783863731257057424205706197821322876729405107233688973109429133176 : Int) * 920461864823407369439112669783358113786795849772061909290231757546781841535301668145224034266300708506578300101680843692830254257339779222448412383164497920 - (16851783188732137055543166137937406537236346371394488105738409934690168963239323006023357777243826920310544894112748582610549204708811594723 : Int) * 831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115) * (30375241539172443191490718102850817754964263042478043006577647999043800770664955048792393130787923380717083903355467841863398390492212714340797608644428431360 : Int) = (-2972835353911536203269209005155819489755045518616785982780507822765469576783347191743878681055492688222293034769694976248021098903630531934238872877971757123 : Int) * 831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115 * 920461864823407369439112669783358113786795849772061909290231757546781841535301668145224034266300708506578300101680843692830254257339779222448412383164497920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P02LogY) * q11EdgeS001G012082P02LogP6) / ((1 : Rat) - (q11EdgeS001G012082P02LogY ^ 2))))) = N3.frac (-2972835353911536203269209005155819489755045518616785982780507822765469576783347191743878681055492688222293034769694976248021098903630531934238872877971757123) (30375241539172443191490718102850817754964263042478043006577647999043800770664955048792393130787923380717083903355467841863398390492212714340797608644428431360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G012082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30375241539172443191490718102850817754964263042478043006577647999043800770664955048792393130787923380717083903355467841863398390492212714340797608644428431360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2896808771054500884198257265362817550178934387443355847032322692779903485361571793441047013357918108054836645446345123468723143624516745981292496551936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2972835353911536203269209005155819489755045518616785982780507822765469576783347191743878681055492688222293034769694976248021098903630531934238872877971757123 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 30375241539172443191490718102850817754964263042478043006577647999043800770664955048792393130787923380717083903355467841863398390492212714340797608644428431360) * (2896808771054500884198257265362817550178934387443355847032322692779903485361571793441047013357918108054836645446345123468723143624516745981292496551936000000000000000000000 : Int) = (3732317992162503138070185046304170546007959660903630120780088397204184052913142903078262648613686910458357939619427456216166983677939343748026242104374439526841300340840749 : Int) * 30375241539172443191490718102850817754964263042478043006577647999043800770664955048792393130787923380717083903355467841863398390492212714340797608644428431360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P02LogY) * q11EdgeS001G012082P02LogP6) / ((1 : Rat) - (q11EdgeS001G012082P02LogY ^ 2))))) + ((q11EdgeS001G012082P02LogK : Rat) * L2.lo)) = N3.frac (3732317992162503138070185046304170546007959660903630120780088397204184052913142903078262648613686910458357939619427456216166983677939343748026242104374439526841300340840749) (2896808771054500884198257265362817550178934387443355847032322692779903485361571793441047013357918108054836645446345123468723143624516745981292496551936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (920461864823407369439112669783358113786795849772061909290231757546781841535301668145224034266300708506578300101680843692830254257339779222448412383164497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6075048307834488638298143620570163550992852608495608601315529599808760154132991009758478626157584676143416780671093568372679678098442542868159521728885686272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-81357390299345590163552502901984724993417049666351696454527680090461783863731257057424205706197821322876729405107233688973109429133176 : Int) * 920461864823407369439112669783358113786795849772061909290231757546781841535301668145224034266300708506578300101680843692830254257339779222448412383164497920 + (16851783188732137055543166137937406537236346371394488105738409934690168963239323006023357777243826920310544894112748582610549204708811594723 : Int) * 831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115) * (6075048307834488638298143620570163550992852608495608601315529599808760154132991009758478626157584676143416780671093568372679678098442542868159521728885686272 : Int) = (-594567070782307018210303709766954764781216082949590905036329462145850919609658300438545421452034858136135947335423647150411617492444815927598272419281301081 : Int) * 831277244495823412611240092140422834842490850951334844329457766846444571477517310968931591660748355299474670673465145848431179005961115 * 920461864823407369439112669783358113786795849772061909290231757546781841535301668145224034266300708506578300101680843692830254257339779222448412383164497920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P02LogY) * q11EdgeS001G012082P02LogP6) / ((1 : Rat) - (q11EdgeS001G012082P02LogY ^ 2))))) = N3.frac (-594567070782307018210303709766954764781216082949590905036329462145850919609658300438545421452034858136135947335423647150411617492444815927598272419281301081) (6075048307834488638298143620570163550992852608495608601315529599808760154132991009758478626157584676143416780671093568372679678098442542868159521728885686272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6075048307834488638298143620570163550992852608495608601315529599808760154132991009758478626157584676143416780671093568372679678098442542868159521728885686272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (997000270170 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (30375241539172443191490718102850817754964263042478043006577647999043800770664955048792393130787923380717083903355467841863398390492212714340797608644428431360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-594567070782307018210303709766954764781216082949590905036329462145850919609658300438545421452034858136135947335423647150411617492444815927598272419281301081 : Int) * 997000270170 + (1 : Int) * 6075048307834488638298143620570163550992852608495608601315529599808760154132991009758478626157584676143416780671093568372679678098442542868159521728885686272) * (30375241539172443191490718102850817754964263042478043006577647999043800770664955048792393130787923380717083903355467841863398390492212714340797608644428431360 : Int) = (-2972835353881068457843893524273652627893304796911068274378317658300964275633198830291946979261152012210329737633730229381729314372817085831166190657706174397 : Int) * 6075048307834488638298143620570163550992852608495608601315529599808760154132991009758478626157584676143416780671093568372679678098442542868159521728885686272 * 997000270170 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P02LogY) * q11EdgeS001G012082P02LogP6) / ((1 : Rat) - (q11EdgeS001G012082P02LogY ^ 2))))) + ((q11EdgeS001G012082P02LogUp - q11EdgeS001G012082P02LogDown) / q11EdgeS001G012082P02LogDown)) = N3.frac (-2972835353881068457843893524273652627893304796911068274378317658300964275633198830291946979261152012210329737633730229381729314372817085831166190657706174397) (30375241539172443191490718102850817754964263042478043006577647999043800770664955048792393130787923380717083903355467841863398390492212714340797608644428431360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G012082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (30375241539172443191490718102850817754964263042478043006577647999043800770664955048792393130787923380717083903355467841863398390492212714340797608644428431360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2896808771054500884198257265362817550178934387443355847032322692779903485361571793441047013357918108054836645446345123468723143624516745981292496551936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2972835353881068457843893524273652627893304796911068274378317658300964275633198830291946979261152012210329737633730229381729314372817085831166190657706174397 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 30375241539172443191490718102850817754964263042478043006577647999043800770664955048792393130787923380717083903355467841863398390492212714340797608644428431360) * (2896808771054500884198257265362817550178934387443355847032322692779903485361571793441047013357918108054836645446345123468723143624516745981292496551936000000000000000000000 : Int) = (3732317992165408768705071403035634145045580411131693641584695663682671199973852251513666406027138161117303794130453895275207620917159427155123055211030514828458121173788371 : Int) * 30375241539172443191490718102850817754964263042478043006577647999043800770664955048792393130787923380717083903355467841863398390492212714340797608644428431360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P02LogY) * q11EdgeS001G012082P02LogP6) / ((1 : Rat) - (q11EdgeS001G012082P02LogY ^ 2))))) + ((q11EdgeS001G012082P02LogUp - q11EdgeS001G012082P02LogDown) / q11EdgeS001G012082P02LogDown)) + ((q11EdgeS001G012082P02LogK : Rat) * L2.hi)) = N3.frac (3732317992165408768705071403035634145045580411131693641584695663682671199973852251513666406027138161117303794130453895275207620917159427155123055211030514828458121173788371) (2896808771054500884198257265362817550178934387443355847032322692779903485361571793441047013357918108054836645446345123468723143624516745981292496551936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2896808771054500884198257265362817550178934387443355847032322692779903485361571793441047013357918108054836645446345123468723143624516745981292496551936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1416637187772 : Int) * 2896808771054500884198257265362817550178934387443355847032322692779903485361571793441047013357918108054836645446345123468723143624516745981292496551936000000000000000000000 ≤ (3732317992162503138070185046304170546007959660903630120780088397204184052913142903078262648613686910458357939619427456216166983677939343748026242104374439526841300340840749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334308116550630288483492318914319389234245080195845054202452996232434049679450024695177627414889887049598910906657967272457046326857406245385912238361381382315545381044224 rfl
  have hInt115 : (3732317992162503138070185046304170546007959660903630120780088397204184052913142903078262648613686910458357939619427456216166983677939343748026242104374439526841300340840749 : Int) * 1099511627776 < ((1416637187772 : Int)+1) * 2896808771054500884198257265362817550178934387443355847032322692779903485361571793441047013357918108054836645446345123468723143624516745981292496551936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2562500654503870595714764946448498160944689307247510792829869696547469435682121768745869385943028221005237734539687156196266097297659339735906584313574618617684454618955775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P02LogY) * q11EdgeS001G012082P02LogP6) / ((1 : Rat) - (q11EdgeS001G012082P02LogY ^ 2))))) + ((q11EdgeS001G012082P02LogK : Rat) * L2.lo))) = N3.frac (1416637187772) 1099511627776 := root129_rdn_cert (1416637187772 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2896808771054500884198257265362817550178934387443355847032322692779903485361571793441047013357918108054836645446345123468723143624516745981292496551936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1416637187774 : Int)-1) * 2896808771054500884198257265362817550178934387443355847032322692779903485361571793441047013357918108054836645446345123468723143624516745981292496551936000000000000000000000 < (3732317992165408768705071403035634145045580411131693641584695663682671199973852251513666406027138161117303794130453895275207620917159427155123055211030514828458121173788371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632274014575839826870991746297279984467755688951866013329332654067360155749022332704542664097520888660714815838949663630930518349845709585566270766766220038703582749392895 rfl
  have hInt119 : (3732317992165408768705071403035634145045580411131693641584695663682671199973852251513666406027138161117303794130453895275207620917159427155123055211030514828458121173788371 : Int) * 1099511627776 ≤ (1416637187774 : Int) * 2896808771054500884198257265362817550178934387443355847032322692779903485361571793441047013357918108054836645446345123468723143624516745981292496551936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2264534756478661057327265519065537565711178698491489833702990038712543329612549460736504349260397219394121829607395459837792625274671036395726225785169779961296417250607104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P02LogY) * q11EdgeS001G012082P02LogP6) / ((1 : Rat) - (q11EdgeS001G012082P02LogY ^ 2))))) + ((q11EdgeS001G012082P02LogUp - q11EdgeS001G012082P02LogDown) / q11EdgeS001G012082P02LogDown)) + ((q11EdgeS001G012082P02LogK : Rat) * L2.hi))) = N3.frac (1416637187774) 1099511627776 := root129_rup_cert (1416637187774 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G012082P02LogPositive.lo = N3.frac (354159296943) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G012082P02LogPositive.hi = N3.frac (708318593887) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1416637187772 : Int) * 274877906944 = (354159296943 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082P02LogY) * q11EdgeS001G012082P02LogP6) / ((1 : Rat) - (q11EdgeS001G012082P02LogY ^ 2))))) + ((q11EdgeS001G012082P02LogK : Rat) * L2.lo))) = q11EdgeS001G012082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1416637187774 : Int) * 549755813888 = (708318593887 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G012082P02LogY * q11EdgeS001G012082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082P02LogY) * q11EdgeS001G012082P02LogP6) / ((1 : Rat) - (q11EdgeS001G012082P02LogY ^ 2))))) + ((q11EdgeS001G012082P02LogUp - q11EdgeS001G012082P02LogDown) / q11EdgeS001G012082P02LogDown)) + ((q11EdgeS001G012082P02LogK : Rat) * L2.hi))) = q11EdgeS001G012082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G012082P02LogValue : QI := ⟨((354159296943 : Rat) / 274877906944), ((708318593887 : Rat) / 549755813888)⟩
theorem q11EdgeS001G012082P02LogValue_exact : logI q11EdgeS001G012082P02LogArgument = q11EdgeS001G012082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082P02LogArgument q11EdgeS001G012082P02LogK q11EdgeS001G012082P02LogPositive q11EdgeS001G012082P02LogValue q11EdgeS001G012082P02LogK_exact q11EdgeS001G012082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P02LogArgument = N3.frac (90971255233188906253054637803529129530818841) (25081225129749536167070217430032246025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt7 : (0 : Int) * 25081225129749536167070217430032246025000000 < (90971255233188906253054637803529129530818841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90971255233188906253054637803529129530818840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P02LogPositive.lo = N3.frac (354159296943) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G012082P02LogPositive.hi = N3.frac (708318593887) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G012082P02LogValue.lo = N3.frac (354159296943) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G012082P02LogValue.hi = N3.frac (708318593887) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (354159296943 : Int) * 274877906944 = (354159296943 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G012082P02LogPositive.lo = q11EdgeS001G012082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (708318593887 : Int) * 549755813888 = (708318593887 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G012082P02LogPositive.hi = q11EdgeS001G012082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082P02AtanMagnitude : Rat := ((9526723024817772185221 : Rat) / 461306450850000000000)
def q11EdgeS001G012082P02AtanReduced : Rat := ((461306450850000000000 : Rat) / 9526723024817772185221)
def q11EdgeS001G012082P02AtanRatio : Rat := ((461306450850000000000 : Rat) / 9526723024817772185221)
def q11EdgeS001G012082P02AtanDown : Rat := ((13310238089 : Rat) / 274877906944)
def q11EdgeS001G012082P02AtanUp : Rat := ((53240952357 : Rat) / 1099511627776)
def q11EdgeS001G012082P02AtanIndex : Nat := 0
theorem q11EdgeS001G012082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082P02AtanArgument = q11EdgeS001G012082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082P02AtanArgument = N3.frac (9526723024817772185221) (461306450850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt5 : (0 : Int) * 461306450850000000000 ≤ (9526723024817772185221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9526723024817772185221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082P02AtanMagnitude = N3.frac (9526723024817772185221) (461306450850000000000) := rfl
  have hInt8 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9526723024817772185221 : Int) * 461306450850000000000 = (9526723024817772185221 : Int) * 461306450850000000000 := rfl
  have hBridge11 : q11EdgeS001G012082P02AtanArgument = q11EdgeS001G012082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082P02AtanMagnitude = q11EdgeS001G012082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G012082P02AtanMagnitude = N3.frac (9526723024817772185221) (461306450850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt5 : (1 : Int) * 461306450850000000000 < (9526723024817772185221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9065416573967772185220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9526723024817772185221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9526723024817772185221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 461306450850000000000 * (9526723024817772185221 : Int) = (461306450850000000000 : Int) * 1 * (9526723024817772185221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082P02AtanMagnitude) = N3.frac (461306450850000000000) (9526723024817772185221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082P02AtanReduced = N3.frac (461306450850000000000) (9526723024817772185221) := rfl
  have hInt14 : (9526723024817772185221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9526723024817772185221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (461306450850000000000 : Int) * 9526723024817772185221 = (461306450850000000000 : Int) * 9526723024817772185221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082P02AtanMagnitude) = q11EdgeS001G012082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082P02AtanIndex_exact : atIdx q11EdgeS001G012082P02AtanReduced = q11EdgeS001G012082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G012082P02AtanReduced = N3.frac (461306450850000000000) (9526723024817772185221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9526723024817772185221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9526723024817772185220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (461306450850000000000 : Int) * 8 < (1 : Int) * 9526723024817772185221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5836271418017772185220 rfl
  have hBridge13 : q11EdgeS001G012082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082P02AtanIndex]
theorem q11EdgeS001G012082P02AtanRatio_exact : (q11EdgeS001G012082P02AtanReduced - (q11EdgeS001G012082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082P02AtanReduced * ((q11EdgeS001G012082P02AtanIndex : Rat) / 4)) = q11EdgeS001G012082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G012082P02AtanReduced = N3.frac (461306450850000000000) (9526723024817772185221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9526723024817772185221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9526723024817772185221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((461306450850000000000 : Int) * 1 - (0 : Int) * 9526723024817772185221) * (9526723024817772185221 : Int) = (461306450850000000000 : Int) * 9526723024817772185221 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082P02AtanReduced - ((q11EdgeS001G012082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (461306450850000000000) (9526723024817772185221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9526723024817772185221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (461306450850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9526723024817772185221 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082P02AtanReduced * ((q11EdgeS001G012082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082P02AtanReduced * ((q11EdgeS001G012082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9526723024817772185221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9526723024817772185221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (461306450850000000000 : Int) * 1 * (9526723024817772185221 : Int) = (461306450850000000000 : Int) * 9526723024817772185221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P02AtanReduced - ((q11EdgeS001G012082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P02AtanReduced * ((q11EdgeS001G012082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (461306450850000000000) (9526723024817772185221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082P02AtanRatio = N3.frac (461306450850000000000) (9526723024817772185221) := rfl
  have hInt35 : (9526723024817772185221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9526723024817772185221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (461306450850000000000 : Int) * 9526723024817772185221 = (461306450850000000000 : Int) * 9526723024817772185221 := rfl
  have hBridge38 : ((q11EdgeS001G012082P02AtanReduced - ((q11EdgeS001G012082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082P02AtanReduced * ((q11EdgeS001G012082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082P02AtanDown_exact : rdn q11EdgeS001G012082P02AtanRatio = q11EdgeS001G012082P02AtanDown := by
  have hBridge1 : q11EdgeS001G012082P02AtanRatio = N3.frac (461306450850000000000) (9526723024817772185221) := rfl
  have hInt2 : 0 < (9526723024817772185221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53240952356 : Int) * 9526723024817772185221 ≤ (461306450850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4521624314186731669324 rfl
  have hInt4 : (461306450850000000000 : Int) * 1099511627776 < ((53240952356 : Int)+1) * 9526723024817772185221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5005098710631040515896 rfl
  have hBridge5 : (rdn q11EdgeS001G012082P02AtanRatio) = N3.frac (53240952356) 1099511627776 := root129_rdn_cert (53240952356 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53240952356 : Int) * 274877906944 = (13310238089 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082P02AtanRatio) = q11EdgeS001G012082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082P02AtanUp_exact : rup q11EdgeS001G012082P02AtanRatio = q11EdgeS001G012082P02AtanUp := by
  have hBridge1 : q11EdgeS001G012082P02AtanRatio = N3.frac (461306450850000000000) (9526723024817772185221) := rfl
  have hInt2 : 0 < (9526723024817772185221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53240952357 : Int)-1) * 9526723024817772185221 < (461306450850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4521624314186731669323 rfl
  have hInt4 : (461306450850000000000 : Int) * 1099511627776 ≤ (53240952357 : Int) * 9526723024817772185221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5005098710631040515897 rfl
  have hBridge5 : (rup q11EdgeS001G012082P02AtanRatio) = N3.frac (53240952357) 1099511627776 := root129_rup_cert (53240952357 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082P02AtanUp = N3.frac (53240952357) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53240952357 : Int) * 1099511627776 = (53240952357 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082P02AtanRatio) = q11EdgeS001G012082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082P02AtanH0 : Rat := ((8526337155574363903073978798352457468872820481908747449337122833350868781832413500545994711546365880859915166733905813 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G012082P02AtanH1 : Rat := ((37591553875809760399623815536678724245524735456758001837670233411306796976544780842531473268987 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G012082P02AtanH2 : Rat := ((298432147652881157566841681194412709600876998084828241688562958378294133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G012082P02AtanH3 : Rat := ((564161340481219511373782638678218098628768188575 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G012082P02AtanH4 : Rat := ((829542039043184760263207 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G012082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082P02AtanP1 : Rat := ((177162437985866371921 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G012082P02AtanP2 : Rat := ((31386529433095947983677966238675497230241 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G012082P02AtanP3 : Rat := ((5560514074282430499011607863402206642847184864135379074462961 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G012082P02AtanP4 : Rat := ((985114229854598249916500187903109460781483907689017222384194117714779262564918081 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G012082P02AtanP5 : Rat := ((174525238655609773325645059804088873391756910337641506700571864745405449479922785001567038250043603601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G012082P02AtanP6 : Rat := ((30919316770292995005441544214406024950722278598782761061976272182763209575425899995618397695966950469447055939170560887521 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G012082P02AtanH6_exact : hsum (-q11EdgeS001G012082P02AtanDown ^ 2) 6 0 = q11EdgeS001G012082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13310238089 : Int) * (13310238089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02AtanDown ^ 2) = (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) := pow_two q11EdgeS001G012082P02AtanDown
  have hBridge8 : (q11EdgeS001G012082P02AtanDown ^ 2) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P02AtanDown ^ 2)) = N3.frac (-177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082P02AtanH5_exact : hsum (-q11EdgeS001G012082P02AtanDown ^ 2) 5 1 = q11EdgeS001G012082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13310238089 : Int) * (13310238089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02AtanDown ^ 2) = (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) := pow_two q11EdgeS001G012082P02AtanDown
  have hBridge8 : (q11EdgeS001G012082P02AtanDown ^ 2) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P02AtanDown ^ 2)) = N3.frac (-177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-177162437985866371921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH6)) = q11EdgeS001G012082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P02AtanDown ^ 2) 5 0 q11EdgeS001G012082P02AtanH6 q11EdgeS001G012082P02AtanH5 q11EdgeS001G012082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bc36bd77522073a0 : q11EdgeS001G012082P02AtanH4 = N3.frac (829542039043184760263207) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanH4_exact : hsum (-q11EdgeS001G012082P02AtanDown ^ 2) 4 2 = q11EdgeS001G012082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13310238089 : Int) * (13310238089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02AtanDown ^ 2) = (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) := pow_two q11EdgeS001G012082P02AtanDown
  have hBridge8 : (q11EdgeS001G012082P02AtanDown ^ 2) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P02AtanDown ^ 2)) = N3.frac (-177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P02AtanH4 = N3.frac (829542039043184760263207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bc36bd77522073a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-177162437985866371921 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-177162437985866371921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH5) = N3.frac (-177162437985866371921) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-177162437985866371921 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829542039043184760263207 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH5)) = N3.frac (829542039043184760263207) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829542039043184760263207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829542039043184760263207 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH5)) = q11EdgeS001G012082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P02AtanDown ^ 2) 4 1 q11EdgeS001G012082P02AtanH5 q11EdgeS001G012082P02AtanH4 q11EdgeS001G012082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1cc559fadfeff6ba : q11EdgeS001G012082P02AtanH3 = N3.frac (564161340481219511373782638678218098628768188575) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanH3_exact : hsum (-q11EdgeS001G012082P02AtanDown ^ 2) 3 3 = q11EdgeS001G012082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13310238089 : Int) * (13310238089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02AtanDown ^ 2) = (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) := pow_two q11EdgeS001G012082P02AtanDown
  have hBridge8 : (q11EdgeS001G012082P02AtanDown ^ 2) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P02AtanDown ^ 2)) = N3.frac (-177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P02AtanH3 = N3.frac (564161340481219511373782638678218098628768188575) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1cc559fadfeff6ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P02AtanH4 = N3.frac (829542039043184760263207) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bc36bd77522073a0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-177162437985866371921 : Int) * (829542039043184760263207 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-146963690048657360756943603397425054114210647 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH4) = N3.frac (-146963690048657360756943603397425054114210647) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-146963690048657360756943603397425054114210647 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564161340481219511373782638678218098628768188575 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH4)) = N3.frac (564161340481219511373782638678218098628768188575) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564161340481219511373782638678218098628768188575 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564161340481219511373782638678218098628768188575 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH4)) = q11EdgeS001G012082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P02AtanDown ^ 2) 3 2 q11EdgeS001G012082P02AtanH4 q11EdgeS001G012082P02AtanH3 q11EdgeS001G012082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8acf3622cecd8d1f : q11EdgeS001G012082P02AtanH2 = N3.frac (298432147652881157566841681194412709600876998084828241688562958378294133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanH2_exact : hsum (-q11EdgeS001G012082P02AtanDown ^ 2) 2 4 = q11EdgeS001G012082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13310238089 : Int) * (13310238089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02AtanDown ^ 2) = (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) := pow_two q11EdgeS001G012082P02AtanDown
  have hBridge8 : (q11EdgeS001G012082P02AtanDown ^ 2) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P02AtanDown ^ 2)) = N3.frac (-177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P02AtanH2 = N3.frac (298432147652881157566841681194412709600876998084828241688562958378294133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8acf3622cecd8d1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P02AtanH3 = N3.frac (564161340481219511373782638678218098628768188575) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1cc559fadfeff6ba
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-177162437985866371921 : Int) * (564161340481219511373782638678218098628768188575 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-99948198497027295285236418092191061682331854460325196382774413002575 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH3) = N3.frac (-99948198497027295285236418092191061682331854460325196382774413002575) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-99948198497027295285236418092191061682331854460325196382774413002575 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298432147652881157566841681194412709600876998084828241688562958378294133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH3)) = N3.frac (298432147652881157566841681194412709600876998084828241688562958378294133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298432147652881157566841681194412709600876998084828241688562958378294133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298432147652881157566841681194412709600876998084828241688562958378294133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH3)) = q11EdgeS001G012082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P02AtanDown ^ 2) 2 3 q11EdgeS001G012082P02AtanH3 q11EdgeS001G012082P02AtanH2 q11EdgeS001G012082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_59173d0926ca9530 : q11EdgeS001G012082P02AtanH1 = N3.frac (37591553875809760399623815536678724245524735456758001837670233411306796976544780842531473268987) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanH1_exact : hsum (-q11EdgeS001G012082P02AtanDown ^ 2) 1 5 = q11EdgeS001G012082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13310238089 : Int) * (13310238089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02AtanDown ^ 2) = (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) := pow_two q11EdgeS001G012082P02AtanDown
  have hBridge8 : (q11EdgeS001G012082P02AtanDown ^ 2) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P02AtanDown ^ 2)) = N3.frac (-177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P02AtanH1 = N3.frac (37591553875809760399623815536678724245524735456758001837670233411306796976544780842531473268987) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_59173d0926ca9530
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P02AtanH2 = N3.frac (298432147652881157566841681194412709600876998084828241688562958378294133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8acf3622cecd8d1f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-177162437985866371921 : Int) * (298432147652881157566841681194412709600876998084828241688562958378294133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-52870966851542474617060785126584170706400458188500074085642092762169443081681487737710239493 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH2) = N3.frac (-52870966851542474617060785126584170706400458188500074085642092762169443081681487737710239493) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-52870966851542474617060785126584170706400458188500074085642092762169443081681487737710239493 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37591553875809760399623815536678724245524735456758001837670233411306796976544780842531473268987 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH2)) = N3.frac (37591553875809760399623815536678724245524735456758001837670233411306796976544780842531473268987) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37591553875809760399623815536678724245524735456758001837670233411306796976544780842531473268987 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37591553875809760399623815536678724245524735456758001837670233411306796976544780842531473268987 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH2)) = q11EdgeS001G012082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P02AtanDown ^ 2) 1 4 q11EdgeS001G012082P02AtanH2 q11EdgeS001G012082P02AtanH1 q11EdgeS001G012082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d561de402f764681 : q11EdgeS001G012082P02AtanH0 = N3.frac (8526337155574363903073978798352457468872820481908747449337122833350868781832413500545994711546365880859915166733905813) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanH0_exact : hsum (-q11EdgeS001G012082P02AtanDown ^ 2) 0 6 = q11EdgeS001G012082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13310238089 : Int) * (13310238089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082P02AtanDown ^ 2) = (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) := pow_two q11EdgeS001G012082P02AtanDown
  have hBridge8 : (q11EdgeS001G012082P02AtanDown ^ 2) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082P02AtanDown ^ 2)) = N3.frac (-177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082P02AtanH0 = N3.frac (8526337155574363903073978798352457468872820481908747449337122833350868781832413500545994711546365880859915166733905813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d561de402f764681
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082P02AtanH1 = N3.frac (37591553875809760399623815536678724245524735456758001837670233411306796976544780842531473268987) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_59173d0926ca9530
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-177162437985866371921 : Int) * (37591553875809760399623815536678724245524735456758001837670233411306796976544780842531473268987 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-6659811332315501335200823334893895789760553851425844690429457006095339307451172488407324277148662602270207416914027 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH1) = N3.frac (-6659811332315501335200823334893895789760553851425844690429457006095339307451172488407324277148662602270207416914027) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-6659811332315501335200823334893895789760553851425844690429457006095339307451172488407324277148662602270207416914027 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8526337155574363903073978798352457468872820481908747449337122833350868781832413500545994711546365880859915166733905813 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH1)) = N3.frac (8526337155574363903073978798352457468872820481908747449337122833350868781832413500545994711546365880859915166733905813) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8526337155574363903073978798352457468872820481908747449337122833350868781832413500545994711546365880859915166733905813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8526337155574363903073978798352457468872820481908747449337122833350868781832413500545994711546365880859915166733905813 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082P02AtanDown ^ 2)) * q11EdgeS001G012082P02AtanH1)) = q11EdgeS001G012082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082P02AtanDown ^ 2) 0 5 q11EdgeS001G012082P02AtanH1 q11EdgeS001G012082P02AtanH0 q11EdgeS001G012082P02AtanH1_exact hBridge33
theorem q11EdgeS001G012082P02AtanP0_exact : (q11EdgeS001G012082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G012082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ff3d4cba03229130 : q11EdgeS001G012082P02AtanP1 = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanP1_exact : (q11EdgeS001G012082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G012082P02AtanP1 = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ff3d4cba03229130
  have hBridge2 : q11EdgeS001G012082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13310238089 : Int) * (13310238089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P02AtanDown ^ 2) = (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) := pow_two q11EdgeS001G012082P02AtanDown
  have hBridge10 : (q11EdgeS001G012082P02AtanDown ^ 2) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (177162437985866371921 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P02AtanP0 * (q11EdgeS001G012082P02AtanDown ^ 2)) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (177162437985866371921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (177162437985866371921 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P02AtanP0 * (q11EdgeS001G012082P02AtanDown ^ 2)) = q11EdgeS001G012082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P02AtanDown ^ 2) 0 q11EdgeS001G012082P02AtanP0 q11EdgeS001G012082P02AtanP1 q11EdgeS001G012082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f43900f5c7f50313 : q11EdgeS001G012082P02AtanP2 = N3.frac (31386529433095947983677966238675497230241) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanP2_exact : (q11EdgeS001G012082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G012082P02AtanP2 = N3.frac (31386529433095947983677966238675497230241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f43900f5c7f50313
  have hBridge2 : q11EdgeS001G012082P02AtanP1 = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_ff3d4cba03229130
  have hBridge3 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13310238089 : Int) * (13310238089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P02AtanDown ^ 2) = (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) := pow_two q11EdgeS001G012082P02AtanDown
  have hBridge10 : (q11EdgeS001G012082P02AtanDown ^ 2) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (177162437985866371921 : Int) * (177162437985866371921 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (31386529433095947983677966238675497230241 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P02AtanP1 * (q11EdgeS001G012082P02AtanDown ^ 2)) = N3.frac (31386529433095947983677966238675497230241) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31386529433095947983677966238675497230241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (31386529433095947983677966238675497230241 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P02AtanP1 * (q11EdgeS001G012082P02AtanDown ^ 2)) = q11EdgeS001G012082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P02AtanDown ^ 2) 1 q11EdgeS001G012082P02AtanP1 q11EdgeS001G012082P02AtanP2 q11EdgeS001G012082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_089ab1b9451d9650 : q11EdgeS001G012082P02AtanP3 = N3.frac (5560514074282430499011607863402206642847184864135379074462961) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanP3_exact : (q11EdgeS001G012082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G012082P02AtanP3 = N3.frac (5560514074282430499011607863402206642847184864135379074462961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_089ab1b9451d9650
  have hBridge2 : q11EdgeS001G012082P02AtanP2 = N3.frac (31386529433095947983677966238675497230241) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f43900f5c7f50313
  have hBridge3 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13310238089 : Int) * (13310238089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P02AtanDown ^ 2) = (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) := pow_two q11EdgeS001G012082P02AtanDown
  have hBridge10 : (q11EdgeS001G012082P02AtanDown ^ 2) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31386529433095947983677966238675497230241 : Int) * (177162437985866371921 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (5560514074282430499011607863402206642847184864135379074462961 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P02AtanP2 * (q11EdgeS001G012082P02AtanDown ^ 2)) = N3.frac (5560514074282430499011607863402206642847184864135379074462961) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5560514074282430499011607863402206642847184864135379074462961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (5560514074282430499011607863402206642847184864135379074462961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P02AtanP2 * (q11EdgeS001G012082P02AtanDown ^ 2)) = q11EdgeS001G012082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P02AtanDown ^ 2) 2 q11EdgeS001G012082P02AtanP2 q11EdgeS001G012082P02AtanP3 q11EdgeS001G012082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5813473e6c64a916 : q11EdgeS001G012082P02AtanP4 = N3.frac (985114229854598249916500187903109460781483907689017222384194117714779262564918081) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanP4_exact : (q11EdgeS001G012082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G012082P02AtanP4 = N3.frac (985114229854598249916500187903109460781483907689017222384194117714779262564918081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5813473e6c64a916
  have hBridge2 : q11EdgeS001G012082P02AtanP3 = N3.frac (5560514074282430499011607863402206642847184864135379074462961) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_089ab1b9451d9650
  have hBridge3 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13310238089 : Int) * (13310238089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P02AtanDown ^ 2) = (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) := pow_two q11EdgeS001G012082P02AtanDown
  have hBridge10 : (q11EdgeS001G012082P02AtanDown ^ 2) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5560514074282430499011607863402206642847184864135379074462961 : Int) * (177162437985866371921 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (985114229854598249916500187903109460781483907689017222384194117714779262564918081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P02AtanP3 * (q11EdgeS001G012082P02AtanDown ^ 2)) = N3.frac (985114229854598249916500187903109460781483907689017222384194117714779262564918081) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (985114229854598249916500187903109460781483907689017222384194117714779262564918081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (985114229854598249916500187903109460781483907689017222384194117714779262564918081 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P02AtanP3 * (q11EdgeS001G012082P02AtanDown ^ 2)) = q11EdgeS001G012082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P02AtanDown ^ 2) 3 q11EdgeS001G012082P02AtanP3 q11EdgeS001G012082P02AtanP4 q11EdgeS001G012082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6324b284ee197028 : q11EdgeS001G012082P02AtanP5 = N3.frac (174525238655609773325645059804088873391756910337641506700571864745405449479922785001567038250043603601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanP5_exact : (q11EdgeS001G012082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G012082P02AtanP5 = N3.frac (174525238655609773325645059804088873391756910337641506700571864745405449479922785001567038250043603601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6324b284ee197028
  have hBridge2 : q11EdgeS001G012082P02AtanP4 = N3.frac (985114229854598249916500187903109460781483907689017222384194117714779262564918081) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5813473e6c64a916
  have hBridge3 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13310238089 : Int) * (13310238089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P02AtanDown ^ 2) = (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) := pow_two q11EdgeS001G012082P02AtanDown
  have hBridge10 : (q11EdgeS001G012082P02AtanDown ^ 2) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (985114229854598249916500187903109460781483907689017222384194117714779262564918081 : Int) * (177162437985866371921 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (174525238655609773325645059804088873391756910337641506700571864745405449479922785001567038250043603601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P02AtanP4 * (q11EdgeS001G012082P02AtanDown ^ 2)) = N3.frac (174525238655609773325645059804088873391756910337641506700571864745405449479922785001567038250043603601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174525238655609773325645059804088873391756910337641506700571864745405449479922785001567038250043603601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (174525238655609773325645059804088873391756910337641506700571864745405449479922785001567038250043603601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P02AtanP4 * (q11EdgeS001G012082P02AtanDown ^ 2)) = q11EdgeS001G012082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P02AtanDown ^ 2) 4 q11EdgeS001G012082P02AtanP4 q11EdgeS001G012082P02AtanP5 q11EdgeS001G012082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_20658f01e54e4bf2 : q11EdgeS001G012082P02AtanP6 = N3.frac (30919316770292995005441544214406024950722278598782761061976272182763209575425899995618397695966950469447055939170560887521) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanP6_exact : (q11EdgeS001G012082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G012082P02AtanP6 = N3.frac (30919316770292995005441544214406024950722278598782761061976272182763209575425899995618397695966950469447055939170560887521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_20658f01e54e4bf2
  have hBridge2 : q11EdgeS001G012082P02AtanP5 = N3.frac (174525238655609773325645059804088873391756910337641506700571864745405449479922785001567038250043603601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_6324b284ee197028
  have hBridge3 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13310238089 : Int) * (13310238089 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (177162437985866371921 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082P02AtanDown ^ 2) = (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanDown) := pow_two q11EdgeS001G012082P02AtanDown
  have hBridge10 : (q11EdgeS001G012082P02AtanDown ^ 2) = N3.frac (177162437985866371921) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174525238655609773325645059804088873391756910337641506700571864745405449479922785001567038250043603601 : Int) * (177162437985866371921 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (30919316770292995005441544214406024950722278598782761061976272182763209575425899995618397695966950469447055939170560887521 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082P02AtanP5 * (q11EdgeS001G012082P02AtanDown ^ 2)) = N3.frac (30919316770292995005441544214406024950722278598782761061976272182763209575425899995618397695966950469447055939170560887521) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30919316770292995005441544214406024950722278598782761061976272182763209575425899995618397695966950469447055939170560887521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (30919316770292995005441544214406024950722278598782761061976272182763209575425899995618397695966950469447055939170560887521 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082P02AtanP5 * (q11EdgeS001G012082P02AtanDown ^ 2)) = q11EdgeS001G012082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082P02AtanDown ^ 2) 5 q11EdgeS001G012082P02AtanP5 q11EdgeS001G012082P02AtanP6 q11EdgeS001G012082P02AtanP5_exact hBridge19
def q11EdgeS001G012082P02AtanSeries : QI := ⟨((111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591 : Rat) / (45045 * 2 ^ 494)), ((111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G012082P02AtanShifted : QI := ⟨((111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591 : Rat) / (45045 * 2 ^ 494)), ((111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G012082P02AtanPositive : QI := ⟨((66900083578424445861549510966778926594900818810074285743851572235747151436292327082858956390075253231019662861038960775525322044970505958053059798268843536804571508563 : Rat) / (859165191650390625 * 2 ^ 494)), ((66900083578464412286205674614463269435614751759794628917227319583254731423987088195421714884824598498839158412494626014386330515620706173333761218078530626024390791341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G012082P02AtanValue : QI := ⟨((836954713591 : Rat) / 549755813888), ((104619339199 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_f1cace0f23f00204 : q11EdgeS001G012082P02AtanSeries.lo = N3.frac (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_939b4ec9d8159781 : q11EdgeS001G012082P02AtanSeries.hi = N3.frac (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanSeries_exact : atser q11EdgeS001G012082P02AtanRatio = q11EdgeS001G012082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082P02AtanRatio q11EdgeS001G012082P02AtanDown q11EdgeS001G012082P02AtanUp q11EdgeS001G012082P02AtanH0 q11EdgeS001G012082P02AtanP6 q11EdgeS001G012082P02AtanSeries
    q11EdgeS001G012082P02AtanDown_exact q11EdgeS001G012082P02AtanUp_exact q11EdgeS001G012082P02AtanH0_exact q11EdgeS001G012082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P02AtanDown = N3.frac (13310238089) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G012082P02AtanUp = N3.frac (53240952357) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082P02AtanH0 = N3.frac (8526337155574363903073978798352457468872820481908747449337122833350868781832413500545994711546365880859915166733905813) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d561de402f764681
  have hBridge7 : q11EdgeS001G012082P02AtanP6 = N3.frac (30919316770292995005441544214406024950722278598782761061976272182763209575425899995618397695966950469447055939170560887521) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_20658f01e54e4bf2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (13310238089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13310238089 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13310238089 : Int) * (8526337155574363903073978798352457468872820481908747449337122833350868781832413500545994711546365880859915166733905813 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (113487577567781817094641976786609329848943547075161145722448570138138333161186821389765121106017007236951678925570418879931111357 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanH0) = N3.frac (113487577567781817094641976786609329848943547075161145722448570138138333161186821389765121106017007236951678925570418879931111357) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13310238089 : Int) * (30919316770292995005441544214406024950722278598782761061976272182763209575425899995618397695966950469447055939170560887521 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (411543467761810285811314804065564655810188020666387855323702667621246041358723332518784930122009145823610634730461666592575658987369 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanP6) = N3.frac (411543467761810285811314804065564655810188020666387855323702667621246041358723332518784930122009145823610634730461666592575658987369) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (411543467761810285811314804065564655810188020666387855323702667621246041358723332518784930122009145823610634730461666592575658987369 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (411543467761810285811314804065564655810188020666387855323702667621246041358723332518784930122009145823610634730461666592575658987369 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanP6) / (13 : Rat)) = N3.frac (411543467761810285811314804065564655810188020666387855323702667621246041358723332518784930122009145823610634730461666592575658987369) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((113487577567781817094641976786609329848943547075161145722448570138138333161186821389765121106017007236951678925570418879931111357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (411543467761810285811314804065564655810188020666387855323702667621246041358723332518784930122009145823610634730461666592575658987369 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanH0) - ((q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanP6) / (13 : Rat))) = N3.frac (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((113487577567781817094641976786609329848943547075161145722448570138138333161186821389765121106017007236951678925570418879931111357 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (411543467761810285811314804065564655810188020666387855323702667621246041358723332518784930122009145823610634730461666592575658987369 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (111473425965857669300772028336282687617203657435243386656822422619431874652862593667382673938931352415027859145441268235448037845192448901444602200691761 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanH0) + ((q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanP6) / (13 : Rat))) = N3.frac (111473425965857669300772028336282687617203657435243386656822422619431874652862593667382673938931352415027859145441268235448037845192448901444602200691761) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((53240952357 : Int) * 274877906944 - (13310238089 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G012082P02AtanUp - q11EdgeS001G012082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((111473425965857669300772028336282687617203657435243386656822422619431874652862593667382673938931352415027859145441268235448037845192448901444602200691761 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanH0) + ((q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P02AtanUp - q11EdgeS001G012082P02AtanDown)) = N3.frac (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082P02AtanSeries.lo = N3.frac (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1cace0f23f00204
  have hBridge52 : q11EdgeS001G012082P02AtanSeries.hi = N3.frac (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_939b4ec9d8159781
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanH0) - ((q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanP6) / (13 : Rat))) = q11EdgeS001G012082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanH0) + ((q11EdgeS001G012082P02AtanDown * q11EdgeS001G012082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G012082P02AtanUp - q11EdgeS001G012082P02AtanDown)) = q11EdgeS001G012082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a81c942a7def0494 : q11EdgeS001G012082P02AtanShifted.lo = N3.frac (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d7a05ad8c67addc : q11EdgeS001G012082P02AtanShifted.hi = N3.frac (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanShifted_exact : atanS q11EdgeS001G012082P02AtanReduced = q11EdgeS001G012082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082P02AtanReduced q11EdgeS001G012082P02AtanRatio q11EdgeS001G012082P02AtanIndex q11EdgeS001G012082P02AtanSeries q11EdgeS001G012082P02AtanShifted
    q11EdgeS001G012082P02AtanIndex_exact q11EdgeS001G012082P02AtanRatio_exact q11EdgeS001G012082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P02AtanSeries.lo = N3.frac (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f1cace0f23f00204
  have hBridge5 : q11EdgeS001G012082P02AtanSeries.hi = N3.frac (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_939b4ec9d8159781
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082P02AtanSeries.lo) = N3.frac (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082P02AtanSeries.hi) = N3.frac (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082P02AtanShifted.lo = N3.frac (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a81c942a7def0494
  have hBridge17 : q11EdgeS001G012082P02AtanShifted.hi = N3.frac (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d7a05ad8c67addc
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082P02AtanSeries.lo) = q11EdgeS001G012082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082P02AtanSeries.hi) = q11EdgeS001G012082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_549a34228eb9a7e6 : q11EdgeS001G012082P02AtanPositive.lo = N3.frac (66900083578424445861549510966778926594900818810074285743851572235747151436292327082858956390075253231019662861038960775525322044970505958053059798268843536804571508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42e25e0eb14aee5d : q11EdgeS001G012082P02AtanPositive.hi = N3.frac (66900083578464412286205674614463269435614751759794628917227319583254731423987088195421714884824598498839158412494626014386330515620706173333761218078530626024390791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G012082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082P02AtanPositive_exact : atanP q11EdgeS001G012082P02AtanMagnitude = q11EdgeS001G012082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082P02AtanMagnitude q11EdgeS001G012082P02AtanReduced q11EdgeS001G012082P02AtanShifted q11EdgeS001G012082P02AtanPositive
    q11EdgeS001G012082P02AtanReduced_exact q11EdgeS001G012082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P02AtanMagnitude = N3.frac (9526723024817772185221) (461306450850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt7 : (1 : Int) * 461306450850000000000 < (9526723024817772185221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9065416573967772185220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082P02AtanShifted.lo = N3.frac (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a81c942a7def0494
  have hBridge24 : q11EdgeS001G012082P02AtanShifted.hi = N3.frac (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5d7a05ad8c67addc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (111473425967953058122269347528909522236487827947240812262720678109056177118276475058299026544129962071309553853325079293736310484233477133787702820181041 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66900083578424445861549510966778926594900818810074285743851572235747151436292327082858956390075253231019662861038960775525322044970505958053059798268843536804571508563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P02AtanShifted.hi) = N3.frac (66900083578424445861549510966778926594900818810074285743851572235747151436292327082858956390075253231019662861038960775525322044970505958053059798268843536804571508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (111473425965857666448775796746937406944792065260880321892219439401364037259603107052147607322978658059848293399917887677826339163093099414895285418224591 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66900083578464412286205674614463269435614751759794628917227319583254731423987088195421714884824598498839158412494626014386330515620706173333761218078530626024390791341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P02AtanShifted.lo) = N3.frac (66900083578464412286205674614463269435614751759794628917227319583254731423987088195421714884824598498839158412494626014386330515620706173333761218078530626024390791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082P02AtanPositive.lo = N3.frac (66900083578424445861549510966778926594900818810074285743851572235747151436292327082858956390075253231019662861038960775525322044970505958053059798268843536804571508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_549a34228eb9a7e6
  have hBridge46 : q11EdgeS001G012082P02AtanPositive.hi = N3.frac (66900083578464412286205674614463269435614751759794628917227319583254731423987088195421714884824598498839158412494626014386330515620706173333761218078530626024390791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_42e25e0eb14aee5d
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66900083578424445861549510966778926594900818810074285743851572235747151436292327082858956390075253231019662861038960775525322044970505958053059798268843536804571508563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66900083578424445861549510966778926594900818810074285743851572235747151436292327082858956390075253231019662861038960775525322044970505958053059798268843536804571508563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082P02AtanShifted.hi) = q11EdgeS001G012082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66900083578464412286205674614463269435614751759794628917227319583254731423987088195421714884824598498839158412494626014386330515620706173333761218078530626024390791341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66900083578464412286205674614463269435614751759794628917227319583254731423987088195421714884824598498839158412494626014386330515620706173333761218078530626024390791341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082P02AtanShifted.lo) = q11EdgeS001G012082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082P02AtanValue_exact : atanI q11EdgeS001G012082P02AtanArgument = q11EdgeS001G012082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082P02AtanArgument q11EdgeS001G012082P02AtanMagnitude q11EdgeS001G012082P02AtanPositive q11EdgeS001G012082P02AtanValue
    q11EdgeS001G012082P02AtanMagnitude_exact q11EdgeS001G012082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P02AtanArgument = N3.frac (9526723024817772185221) (461306450850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt7 : (0 : Int) * 461306450850000000000 ≤ (9526723024817772185221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9526723024817772185221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082P02AtanPositive.lo = N3.frac (66900083578424445861549510966778926594900818810074285743851572235747151436292327082858956390075253231019662861038960775525322044970505958053059798268843536804571508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_549a34228eb9a7e6
  have hBridge10 : q11EdgeS001G012082P02AtanPositive.hi = N3.frac (66900083578464412286205674614463269435614751759794628917227319583254731423987088195421714884824598498839158412494626014386330515620706173333761218078530626024390791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_42e25e0eb14aee5d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1673909427182 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66900083578424445861549510966778926594900818810074285743851572235747151436292327082858956390075253231019662861038960775525322044970505958053059798268843536804571508563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7465230032595480786943586674612782535846609753572138890657794160107469501787122060166485088512764142415775005692106818088580981346404650054247197851384978296052645888 rfl
  have hInt13 : (66900083578424445861549510966778926594900818810074285743851572235747151436292327082858956390075253231019662861038960775525322044970505958053059798268843536804571508563 : Int) * 1099511627776 < ((1673909427182 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36478258545211978607613928080397585039917641289035244075108057479369052365442984926808261290391922057863726279421568597013123413801576853577578107748615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G012082P02AtanPositive.lo) = N3.frac (1673909427182) 1099511627776 := root129_rdn_cert (1673909427182 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1673909427184 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66900083578464412286205674614463269435614751759794628917227319583254731423987088195421714884824598498839158412494626014386330515620706173333761218078530626024390791341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7465290084873374769235641741830718470018045250662106863465551289419788335900370591815903240064301870345526797585707184512836389788070000405805493546226466087675887615 rfl
  have hInt17 : (66900083578464412286205674614463269435614751759794628917227319583254731423987088195421714884824598498839158412494626014386330515620706173333761218078530626024390791341 : Int) * 1099511627776 ≤ (1673909427184 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36478198492934084625321873013179649105746205791945276102300300350056733531329736395158843138840384329933974487527968230588868005359911503226019812053773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G012082P02AtanPositive.hi) = N3.frac (1673909427184) 1099511627776 := root129_rup_cert (1673909427184 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082P02AtanValue.lo = N3.frac (836954713591) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G012082P02AtanValue.hi = N3.frac (104619339199) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1673909427182 : Int) * 549755813888 = (836954713591 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082P02AtanPositive.lo) = q11EdgeS001G012082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1673909427184 : Int) * 68719476736 = (104619339199 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082P02AtanPositive.hi) = q11EdgeS001G012082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082P02 : EV := ⟨⟨((-589962874219 : Rat) / 1099511627776), ((-73745359277 : Rat) / 137438953472)⟩, ⟨((354159296943 : Rat) / 549755813888), ((708318593887 : Rat) / 1099511627776)⟩, ⟨((836954713591 : Rat) / 549755813888), ((104619339199 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G012082P02AtU_exact : edge q11EdgeS001G012082P02U q11EdgeS001G012082Y = q11EdgeS001G012082P02 := by
  refine q11Edge082_exact q11EdgeS001G012082P02U q11EdgeS001G012082Y q11EdgeS001G012082P02LogArgument q11EdgeS001G012082P02AtanArgument q11EdgeS001G012082P02LogValue q11EdgeS001G012082P02AtanValue q11EdgeS001G012082P02
    q11EdgeS001G012082P02LogArgument_exact q11EdgeS001G012082P02AtanArgument_exact q11EdgeS001G012082P02LogValue_exact q11EdgeS001G012082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082P02U = N3.frac (9526723024817772185221) (5008115926149227645000) := rfl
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
  have hInt18 : (0 : Int) * 5008115926149227645000 ≤ (9526723024817772185221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9526723024817772185221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082P02LogValue.lo = N3.frac (354159296943) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G012082P02LogValue.hi = N3.frac (708318593887) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (354159296943 : Int) * (549755813888 : Int) = (354159296943 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.lo) = N3.frac (354159296943) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (708318593887 : Int) * (1099511627776 : Int) = (708318593887 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.hi) = N3.frac (708318593887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082P02AtanValue.lo = N3.frac (836954713591) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G012082P02AtanValue.hi = N3.frac (104619339199) (68719476736) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((354159296943 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195596516945 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.lo) - (1 : Rat)) = N3.frac (-195596516945) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (550648169405124709143912906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9526723024817772185221 : Int) * (-195596516945 : Int) * (550648169405124709143912906752000 : Int) = (-372678768310818206552745801013969 : Int) * 5008115926149227645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.lo) - (1 : Rat))) = N3.frac (-372678768310818206552745801013969) (550648169405124709143912906752000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (836954713591 : Int) * (4301938823477536790186819584 : Int) = (603269700701316357034921875 : Int) * 1001623185229845529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082P02AtanValue.lo) = N3.frac (603269700701316357034921875) (4301938823477536790186819584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (550648169405124709143912906752000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42357551492701900703377915904000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-372678768310818206552745801013969 : Int) * 4301938823477536790186819584 + (603269700701316357034921875 : Int) * 550648169405124709143912906752000) * (42357551492701900703377915904000 : Int) = (-22727711278542285604021215462613 : Int) * 550648169405124709143912906752000 * 4301938823477536790186819584 := rfl
  have hBridge57 : ((q11EdgeS001G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P02AtanValue.lo)) = N3.frac (-22727711278542285604021215462613) (42357551492701900703377915904000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((708318593887 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-391193033889 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.hi) - (1 : Rat)) = N3.frac (-391193033889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9526723024817772185221 : Int) * (-391193033889 : Int) * (5506481694051247091439129067520000 : Int) = (-3726787683098655342502640237954469 : Int) * 5008115926149227645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.hi) - (1 : Rat))) = N3.frac (-3726787683098655342502640237954469) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537742352934692098773352448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (104619339199 : Int) * (537742352934692098773352448 : Int) = (75408712587754643545546875 : Int) * 1001623185229845529 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082P02AtanValue.hi) = N3.frac (75408712587754643545546875) (537742352934692098773352448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537742352934692098773352448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5506481694051247091439129067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3726787683098655342502640237954469 : Int) * 537742352934692098773352448 + (75408712587754643545546875 : Int) * 5506481694051247091439129067520000) * (5506481694051247091439129067520000 : Int) = (-2954602466200047792596240237954469 : Int) * 5506481694051247091439129067520000 * 537742352934692098773352448 := rfl
  have hBridge77 : ((q11EdgeS001G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P02AtanValue.hi)) = N3.frac (-2954602466200047792596240237954469) (5506481694051247091439129067520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42357551492701900703377915904000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-589962874219 : Int) * 42357551492701900703377915904000 ≤ (-22727711278542285604021215462613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20724556204315044358271178637312 rfl
  have hInt80 : (-22727711278542285604021215462613 : Int) * 1099511627776 < ((-589962874219 : Int)+1) * 42357551492701900703377915904000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21632995288386856345106737266687 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P02AtanValue.lo))) = N3.frac (-589962874219) 1099511627776 := root129_rdn_cert (-589962874219 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5506481694051247091439129067520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-589962874216 : Int)-1) * 5506481694051247091439129067520000 < (-2954602466200047792596240237954469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3170395272202254402462473368109055 rfl
  have hInt84 : (-2954602466200047792596240237954469 : Int) * 1099511627776 ≤ (-589962874216 : Int) * 5506481694051247091439129067520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2336086421848992688976655699410944 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P02AtanValue.hi))) = N3.frac (-589962874216) 1099511627776 := root129_rup_cert (-589962874216 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082P02.g.lo = N3.frac (-589962874219) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-589962874219 : Int) * 1099511627776 = (-589962874219 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P02AtanValue.lo))) = q11EdgeS001G012082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082P02.g.hi = N3.frac (-73745359277) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-589962874216 : Int) * 137438953472 = (-73745359277 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082P02AtanValue.hi))) = q11EdgeS001G012082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082P02.l.lo = N3.frac (354159296943) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (354159296943 : Int) * 549755813888 = (354159296943 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.lo) = q11EdgeS001G012082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082P02.l.hi = N3.frac (708318593887) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (708318593887 : Int) * 1099511627776 = (708318593887 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082P02LogValue.hi) = q11EdgeS001G012082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082P02.a.lo = N3.frac (836954713591) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (836954713591 : Int) * 549755813888 = (836954713591 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G012082P02AtanValue.lo = q11EdgeS001G012082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082P02.a.hi = N3.frac (104619339199) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (104619339199 : Int) * 68719476736 = (104619339199 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G012082P02AtanValue.hi = q11EdgeS001G012082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082P02_exact : edge (q11EdgeS001G012082X - pinnedEdge 2) q11EdgeS001G012082Y = q11EdgeS001G012082P02 := by
  rw [q11EdgeS001G012082P02U_exact]
  exact q11EdgeS001G012082P02AtU_exact

end Li2Lean.P0.Q11Data
end
