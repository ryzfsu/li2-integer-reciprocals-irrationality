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
def q11EdgeS001G012082F01U : Rat := ((19542954877116227475221 : Rat) / 5008115926149227645000)
def q11EdgeS001G012082F01LogArgument : Rat := ((382139888970596765202159286031630248168998841 : Rat) / 25081225129749536167070217430032246025000000)
def q11EdgeS001G012082F01AtanArgument : Rat := ((19542954877116227475221 : Rat) / 461306450850000000000)
theorem q11EdgeS001G012082F01U_exact : q11EdgeS001G012082X + frequencyEdge 1 = q11EdgeS001G012082F01U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 2 + (3 : Int) * 5008115926149227645000) * (5008115926149227645000 : Int) = (19542954877116227475221 : Int) * 5008115926149227645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G012082X + frequencyEdge 1) = N3.frac (19542954877116227475221) (5008115926149227645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082F01U = N3.frac (19542954877116227475221) (5008115926149227645000) := rfl
  have hInt9 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19542954877116227475221 : Int) * 5008115926149227645000 = (19542954877116227475221 : Int) * 5008115926149227645000 := rfl
  have hBridge12 : (q11EdgeS001G012082X + frequencyEdge 1) = q11EdgeS001G012082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082F01LogArgument_exact : q11EdgeS001G012082F01U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082F01LogArgument := by
  have hBridge1 : q11EdgeS001G012082F01U = N3.frac (19542954877116227475221) (5008115926149227645000) := rfl
  have hInt2 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19542954877116227475221 : Int) * (19542954877116227475221 : Int) * (25081225129749536167070217430032246025000000 : Int) = (381927085329000941736436786031630248168998841 : Int) * 5008115926149227645000 * 5008115926149227645000 := rfl
  have hBridge6 : (q11EdgeS001G012082F01U * q11EdgeS001G012082F01U) = N3.frac (381927085329000941736436786031630248168998841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01U ^ 2) = (q11EdgeS001G012082F01U * q11EdgeS001G012082F01U) := pow_two q11EdgeS001G012082F01U
  have hBridge8 : (q11EdgeS001G012082F01U ^ 2) = N3.frac (381927085329000941736436786031630248168998841) (25081225129749536167070217430032246025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((381927085329000941736436786031630248168998841 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 25081225129749536167070217430032246025000000) * (25081225129749536167070217430032246025000000 : Int) = (382139888970596765202159286031630248168998841 : Int) * 25081225129749536167070217430032246025000000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082F01U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (382139888970596765202159286031630248168998841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082F01LogArgument = N3.frac (382139888970596765202159286031630248168998841) (25081225129749536167070217430032246025000000) := rfl
  have hInt23 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (382139888970596765202159286031630248168998841 : Int) * 25081225129749536167070217430032246025000000 = (382139888970596765202159286031630248168998841 : Int) * 25081225129749536167070217430032246025000000 := rfl
  have hBridge26 : ((q11EdgeS001G012082F01U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082F01AtanArgument_exact : q11EdgeS001G012082F01U / q11EdgeS001G012082Y = q11EdgeS001G012082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G012082F01U = N3.frac (19542954877116227475221) (5008115926149227645000) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19542954877116227475221 : Int) * 1001623185229845529 * (461306450850000000000 : Int) = (19542954877116227475221 : Int) * 5008115926149227645000 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082F01U / q11EdgeS001G012082Y) = N3.frac (19542954877116227475221) (461306450850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082F01AtanArgument = N3.frac (19542954877116227475221) (461306450850000000000) := rfl
  have hInt10 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19542954877116227475221 : Int) * 461306450850000000000 = (19542954877116227475221 : Int) * 461306450850000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082F01U / q11EdgeS001G012082Y) = q11EdgeS001G012082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082F01LogK : Int := 4
def q11EdgeS001G012082F01LogDown : Rat := ((523508183395 : Rat) / 549755813888)
def q11EdgeS001G012082F01LogUp : Rat := ((1047016366791 : Rat) / 1099511627776)
def q11EdgeS001G012082F01LogY : Rat := ((-26247630493 : Rat) / 1073263997283)
theorem q11EdgeS001G012082F01LogK_exact : logRed q11EdgeS001G012082F01LogArgument = q11EdgeS001G012082F01LogK := by
  have hBridge1 : q11EdgeS001G012082F01LogArgument = N3.frac (382139888970596765202159286031630248168998841) (25081225129749536167070217430032246025000000) := rfl
  have hInt2 : (25081225129749536167070217430032246025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5867243111552562875336357549192998013797239 : Int) * 382139888970596765202159286031630248168998841 + (89393864120009395963245144985164874660773256 : Int) * 25081225129749536167070217430032246025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082F01LogArgument.num = (382139888970596765202159286031630248168998841 : Int) ∧ q11EdgeS001G012082F01LogArgument.den = (25081225129749536167070217430032246025000000 : Nat) := N3.canonical hInt2 (-5867243111552562875336357549192998013797239) (89393864120009395963245144985164874660773256) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 382139888970596765202159286031630248168998841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (382139888970596765202159286031630248168998841 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 382139888970596765202159286031630248168998841 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25081225129749536167070217430032246025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25081225129749536167070217430032246025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25081225129749536167070217430032246025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (401299602075992578673123478880515936400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (382139888970596765202159286031630248168998841 : Int) * 1 * (401299602075992578673123478880515936400000000 : Int) = (382139888970596765202159286031630248168998841 : Int) * 25081225129749536167070217430032246025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082F01LogArgument / pow2z (4 : Int)) = N3.frac (382139888970596765202159286031630248168998841) (401299602075992578673123478880515936400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (401299602075992578673123478880515936400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401299602075992578673123478880515936399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (382139888970596765202159286031630248168998841 : Int) * 3 ≤ (4 : Int) * 401299602075992578673123478880515936400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 458778741392180019086016057427173001093003477 rfl
  have hBridge42 : (q11EdgeS001G012082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (401299602075992578673123478880515936400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401299602075992578673123478880515936399999999 rfl
  have hInt45 : (2 : Int) * 401299602075992578673123478880515936400000000 ≤ (382139888970596765202159286031630248168998841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 343820462759805138260230900333858871706996523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G012082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G012082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 382139888970596765202159286031630248168998841 : Int) - (Nat.log2 25081225129749536167070217430032246025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G012082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G012082F01LogDown_exact : rdn (q11EdgeS001G012082F01LogArgument / pow2z q11EdgeS001G012082F01LogK) = q11EdgeS001G012082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G012082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G012082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F01LogArgument = N3.frac (382139888970596765202159286031630248168998841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401299602075992578673123478880515936400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382139888970596765202159286031630248168998841 : Int) * 1 * (401299602075992578673123478880515936400000000 : Int) = (382139888970596765202159286031630248168998841 : Int) * 25081225129749536167070217430032246025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F01LogArgument / pow2z q11EdgeS001G012082F01LogK) = N3.frac (382139888970596765202159286031630248168998841) (401299602075992578673123478880515936400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401299602075992578673123478880515936400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1047016366790 : Int) * 401299602075992578673123478880515936400000000 ≤ (382139888970596765202159286031630248168998841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 322267104209246416148661337032047052167407616 rfl
  have hInt18 : (382139888970596765202159286031630248168998841 : Int) * 1099511627776 < ((1047016366790 : Int)+1) * 401299602075992578673123478880515936400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79032497866746162524462141848468884232592383 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082F01LogArgument / pow2z q11EdgeS001G012082F01LogK)) = N3.frac (1047016366790) 1099511627776 := root129_rdn_cert (1047016366790 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082F01LogDown = N3.frac (523508183395) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047016366790 : Int) * 549755813888 = (523508183395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082F01LogArgument / pow2z q11EdgeS001G012082F01LogK)) = q11EdgeS001G012082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082F01LogUp_exact : rup (q11EdgeS001G012082F01LogArgument / pow2z q11EdgeS001G012082F01LogK) = q11EdgeS001G012082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G012082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G012082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F01LogArgument = N3.frac (382139888970596765202159286031630248168998841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (401299602075992578673123478880515936400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (382139888970596765202159286031630248168998841 : Int) * 1 * (401299602075992578673123478880515936400000000 : Int) = (382139888970596765202159286031630248168998841 : Int) * 25081225129749536167070217430032246025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F01LogArgument / pow2z q11EdgeS001G012082F01LogK) = N3.frac (382139888970596765202159286031630248168998841) (401299602075992578673123478880515936400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (401299602075992578673123478880515936400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1047016366791 : Int)-1) * 401299602075992578673123478880515936400000000 < (382139888970596765202159286031630248168998841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 322267104209246416148661337032047052167407615 rfl
  have hInt18 : (382139888970596765202159286031630248168998841 : Int) * 1099511627776 ≤ (1047016366791 : Int) * 401299602075992578673123478880515936400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79032497866746162524462141848468884232592384 rfl
  have hBridge19 : (rup (q11EdgeS001G012082F01LogArgument / pow2z q11EdgeS001G012082F01LogK)) = N3.frac (1047016366791) 1099511627776 := root129_rup_cert (1047016366791 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082F01LogUp = N3.frac (1047016366791) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1047016366791 : Int) * 1099511627776 = (1047016366791 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082F01LogArgument / pow2z q11EdgeS001G012082F01LogK)) = q11EdgeS001G012082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082F01LogY_exact : logCoordinate q11EdgeS001G012082F01LogDown = q11EdgeS001G012082F01LogY := by
  have hBridge1 : q11EdgeS001G012082F01LogDown = N3.frac (523508183395) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((523508183395 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-26247630493 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082F01LogDown - (1 : Rat)) = N3.frac (-26247630493) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((523508183395 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1073263997283 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082F01LogDown + (1 : Rat)) = N3.frac (1073263997283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26247630493 : Int) * 549755813888 * (1073263997283 : Int) = (-26247630493 : Int) * 549755813888 * (1073263997283 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082F01LogDown - (1 : Rat)) / (q11EdgeS001G012082F01LogDown + (1 : Rat))) = N3.frac (-26247630493) (1073263997283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082F01LogDown = ((q11EdgeS001G012082F01LogDown - (1 : Rat)) / (q11EdgeS001G012082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082F01LogDown = N3.frac (-26247630493) (1073263997283) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt23 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26247630493 : Int) * 1073263997283 = (-26247630493 : Int) * 1073263997283 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082F01LogDown = q11EdgeS001G012082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082F01LogH0 : Rat := ((37187214717169594453970781675005700024061432838679419034941256763813067094410175086158653793237936594629084131483216983868 : Rat) / 37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565)
def q11EdgeS001G012082F01LogH1 : Rat := ((10762881446076390206052739887986457895298158796695683894489378881149136742926165586617135772306047 : Rat) / 32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085)
def q11EdgeS001G012082F01LogH2 : Rat := ((5606558758587065398497465573226026347266901354802779577568485277940654048 : Rat) / 28020817513281074729000340534408026254006169887783285534708905190051467765)
def q11EdgeS001G012082F01LogH3 : Rat := ((4867430428897210899691391183143611993388657614157 : Rat) / 34056162946346708061369426186685154157804890100639)
def q11EdgeS001G012082F01LogH4 : Rat := ((469520449239303382074460 : Rat) / 4223617228834239248400993)
def q11EdgeS001G012082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082F01LogP1 : Rat := ((688938106497063423049 : Rat) / 1151895607863883431382089)
def q11EdgeS001G012082F01LogP2 : Rat := ((474635714583759102721581656921189144456401 : Rat) / 1326863491416105508884523098182538473680710003921)
def q11EdgeS001G012082F01LogP3 : Rat := ((326994630481215627581577381864428030846168723079584423398986649 : Rat) / 1528408227997149530672745847331346886582154721151815574620485737639170969)
def q11EdgeS001G012082F01LogP4 : Rat := ((225279061558435633389289195894489427264877068095790565364539546624428029229789872801 : Rat) / 1760566724852937497458843462373285439855936198181833024908285839125273393322492814704127835374241)
def q11EdgeS001G012082F01LogP5 : Rat := ((155203330103504035069629663779829047141196799769166283752791801461429147357752803156202236083459361590249 : Rat) / 2027989077709400847811497242674090799360620887777771417630908717442687974128599853368734026154654570222474984591179369449)
def q11EdgeS001G012082F01LogP6 : Rat := ((106925488363546752414079861826986086480393635858273925647533001958206155378486293351850832825500325004507627649927400080249201 : Rat) / 2336031711409386622453134382003510464290397953936941346479833511227080769333838938047902157780071150056474889481000139699368520946477833612398961)
theorem q11EdgeS001G012082F01LogH6_exact : hsum (q11EdgeS001G012082F01LogY ^ 2) 6 0 = q11EdgeS001G012082F01LogH6 := by
  have hBridge1 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt2 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge6 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge8 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082F01LogH5_exact : hsum (q11EdgeS001G012082F01LogY ^ 2) 5 1 = q11EdgeS001G012082F01LogH5 := by
  have hBridge1 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt2 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge6 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge8 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (688938106497063423049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1151895607863883431382089 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH6)) = q11EdgeS001G012082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F01LogY ^ 2) 5 0 q11EdgeS001G012082F01LogH6 q11EdgeS001G012082F01LogH5 q11EdgeS001G012082F01LogH6_exact hBridge32
theorem q11EdgeS001G012082F01LogH4_exact : hsum (q11EdgeS001G012082F01LogY ^ 2) 4 2 = q11EdgeS001G012082F01LogH4 := by
  have hBridge1 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt2 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge6 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge8 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F01LogH4 = N3.frac (469520449239303382074460) (4223617228834239248400993) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12670851686502717745202979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (688938106497063423049 : Int) * (1 : Int) * (12670851686502717745202979 : Int) = (688938106497063423049 : Int) * 1151895607863883431382089 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH5) = N3.frac (688938106497063423049) (12670851686502717745202979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12670851686502717745202979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4223617228834239248400993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12670851686502717745202979 + (688938106497063423049 : Int) * 9) * (4223617228834239248400993 : Int) = (469520449239303382074460 : Int) * 9 * 12670851686502717745202979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH5)) = N3.frac (469520449239303382074460) (4223617228834239248400993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4223617228834239248400993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4223617228834239248400993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (469520449239303382074460 : Int) * 4223617228834239248400993 = (469520449239303382074460 : Int) * 4223617228834239248400993 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH5)) = q11EdgeS001G012082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F01LogY ^ 2) 4 1 q11EdgeS001G012082F01LogH5 q11EdgeS001G012082F01LogH4 q11EdgeS001G012082F01LogH5_exact hBridge32
theorem q11EdgeS001G012082F01LogH3_exact : hsum (q11EdgeS001G012082F01LogY ^ 2) 3 3 = q11EdgeS001G012082F01LogH3 := by
  have hBridge1 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt2 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge6 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge8 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F01LogH3 = N3.frac (4867430428897210899691391183143611993388657614157) (34056162946346708061369426186685154157804890100639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F01LogH4 = N3.frac (469520449239303382074460) (4223617228834239248400993) := rfl
  have hInt19 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4223617228834239248400993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4865166135192386865909918026669307736829270014377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (688938106497063423049 : Int) * (469520449239303382074460 : Int) * (4865166135192386865909918026669307736829270014377 : Int) = (323470529260576254496165210614893794198228540 : Int) * 1151895607863883431382089 * 4223617228834239248400993 := rfl
  have hBridge23 : ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH4) = N3.frac (323470529260576254496165210614893794198228540) (4865166135192386865909918026669307736829270014377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4865166135192386865909918026669307736829270014377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34056162946346708061369426186685154157804890100639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4865166135192386865909918026669307736829270014377 + (323470529260576254496165210614893794198228540 : Int) * 7) * (34056162946346708061369426186685154157804890100639 : Int) = (4867430428897210899691391183143611993388657614157 : Int) * 7 * 4865166135192386865909918026669307736829270014377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH4)) = N3.frac (4867430428897210899691391183143611993388657614157) (34056162946346708061369426186685154157804890100639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34056162946346708061369426186685154157804890100639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34056162946346708061369426186685154157804890100639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4867430428897210899691391183143611993388657614157 : Int) * 34056162946346708061369426186685154157804890100639 = (4867430428897210899691391183143611993388657614157 : Int) * 34056162946346708061369426186685154157804890100639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH4)) = q11EdgeS001G012082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F01LogY ^ 2) 3 2 q11EdgeS001G012082F01LogH4 q11EdgeS001G012082F01LogH3 q11EdgeS001G012082F01LogH4_exact hBridge32
theorem q11EdgeS001G012082F01LogH2_exact : hsum (q11EdgeS001G012082F01LogY ^ 2) 2 4 = q11EdgeS001G012082F01LogH2 := by
  have hBridge1 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt2 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge6 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge8 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F01LogH2 = N3.frac (5606558758587065398497465573226026347266901354802779577568485277940654048) (28020817513281074729000340534408026254006169887783285534708905190051467765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F01LogH3 = N3.frac (4867430428897210899691391183143611993388657614157) (34056162946346708061369426186685154157804890100639) := rfl
  have hInt19 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34056162946346708061369426186685154157804890100639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5604163502656214945800068106881605250801233977556657106941781038010293553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (688938106497063423049 : Int) * (4867430428897210899691391183143611993388657614157 : Int) * (5604163502656214945800068106881605250801233977556657106941781038010293553 : Int) = (479051186170090539479493268884219293133475449224494125340847986072099 : Int) * 1151895607863883431382089 * 34056162946346708061369426186685154157804890100639 := rfl
  have hBridge23 : ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH3) = N3.frac (479051186170090539479493268884219293133475449224494125340847986072099) (5604163502656214945800068106881605250801233977556657106941781038010293553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5604163502656214945800068106881605250801233977556657106941781038010293553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28020817513281074729000340534408026254006169887783285534708905190051467765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5604163502656214945800068106881605250801233977556657106941781038010293553 + (479051186170090539479493268884219293133475449224494125340847986072099 : Int) * 5) * (28020817513281074729000340534408026254006169887783285534708905190051467765 : Int) = (5606558758587065398497465573226026347266901354802779577568485277940654048 : Int) * 5 * 5604163502656214945800068106881605250801233977556657106941781038010293553 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH3)) = N3.frac (5606558758587065398497465573226026347266901354802779577568485277940654048) (28020817513281074729000340534408026254006169887783285534708905190051467765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28020817513281074729000340534408026254006169887783285534708905190051467765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28020817513281074729000340534408026254006169887783285534708905190051467765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5606558758587065398497465573226026347266901354802779577568485277940654048 : Int) * 28020817513281074729000340534408026254006169887783285534708905190051467765 = (5606558758587065398497465573226026347266901354802779577568485277940654048 : Int) * 28020817513281074729000340534408026254006169887783285534708905190051467765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH3)) = q11EdgeS001G012082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F01LogY ^ 2) 2 3 q11EdgeS001G012082F01LogH3 q11EdgeS001G012082F01LogH2 q11EdgeS001G012082F01LogH3_exact hBridge32
theorem q11EdgeS001G012082F01LogH1_exact : hsum (q11EdgeS001G012082F01LogY ^ 2) 1 5 = q11EdgeS001G012082F01LogH1 := by
  have hBridge1 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt2 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge6 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge8 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F01LogH1 = N3.frac (10762881446076390206052739887986457895298158796695683894489378881149136742926165586617135772306047) (32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F01LogH2 = N3.frac (5606558758587065398497465573226026347266901354802779577568485277940654048) (28020817513281074729000340534408026254006169887783285534708905190051467765) := rfl
  have hInt19 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28020817513281074729000340534408026254006169887783285534708905190051467765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (688938106497063423049 : Int) * (5606558758587065398497465573226026347266901354802779577568485277940654048 : Int) * (32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085 : Int) = (3862571975105499359807617927491318400770918917815408938743197605799339288709496758576778352352 : Int) * 1151895607863883431382089 * 28020817513281074729000340534408026254006169887783285534708905190051467765 := rfl
  have hBridge23 : ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH2) = N3.frac (3862571975105499359807617927491318400770918917815408938743197605799339288709496758576778352352) (32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085 + (3862571975105499359807617927491318400770918917815408938743197605799339288709496758576778352352 : Int) * 3) * (32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085 : Int) = (10762881446076390206052739887986457895298158796695683894489378881149136742926165586617135772306047 : Int) * 3 * 32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH2)) = N3.frac (10762881446076390206052739887986457895298158796695683894489378881149136742926165586617135772306047) (32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10762881446076390206052739887986457895298158796695683894489378881149136742926165586617135772306047 : Int) * 32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085 = (10762881446076390206052739887986457895298158796695683894489378881149136742926165586617135772306047 : Int) * 32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH2)) = q11EdgeS001G012082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F01LogY ^ 2) 1 4 q11EdgeS001G012082F01LogH2 q11EdgeS001G012082F01LogH1 q11EdgeS001G012082F01LogH2_exact hBridge32
theorem q11EdgeS001G012082F01LogH0_exact : hsum (q11EdgeS001G012082F01LogY ^ 2) 0 6 = q11EdgeS001G012082F01LogH0 := by
  have hBridge1 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt2 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge6 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge8 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F01LogH0 = N3.frac (37187214717169594453970781675005700024061432838679419034941256763813067094410175086158653793237936594629084131483216983868) (37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F01LogH1 = N3.frac (10762881446076390206052739887986457895298158796695683894489378881149136742926165586617135772306047) (32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085) := rfl
  have hInt19 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (688938106497063423049 : Int) * (10762881446076390206052739887986457895298158796695683894489378881149136742926165586617135772306047 : Int) * (37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565 : Int) = (7414959163912244093332225980702035783383229420276378374596944030454235385844441065196647069269473883709413978261877303 : Int) * 1151895607863883431382089 * 32277056622303854120078796810176899730692163633333605456651907050630012210912368269575676981861085 := rfl
  have hBridge23 : ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH1) = N3.frac (7414959163912244093332225980702035783383229420276378374596944030454235385844441065196647069269473883709413978261877303) (37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565 + (7414959163912244093332225980702035783383229420276378374596944030454235385844441065196647069269473883709413978261877303 : Int) * 1) * (37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565 : Int) = (37187214717169594453970781675005700024061432838679419034941256763813067094410175086158653793237936594629084131483216983868 : Int) * 1 * 37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH1)) = N3.frac (37187214717169594453970781675005700024061432838679419034941256763813067094410175086158653793237936594629084131483216983868) (37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37187214717169594453970781675005700024061432838679419034941256763813067094410175086158653793237936594629084131483216983868 : Int) * 37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565 = (37187214717169594453970781675005700024061432838679419034941256763813067094410175086158653793237936594629084131483216983868 : Int) * 37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082F01LogY ^ 2) * q11EdgeS001G012082F01LogH1)) = q11EdgeS001G012082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F01LogY ^ 2) 0 5 q11EdgeS001G012082F01LogH1 q11EdgeS001G012082F01LogH0 q11EdgeS001G012082F01LogH1_exact hBridge32
theorem q11EdgeS001G012082F01LogP0_exact : (q11EdgeS001G012082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082F01LogP0 := by
  have hBridge1 : q11EdgeS001G012082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082F01LogP1_exact : (q11EdgeS001G012082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082F01LogP1 := by
  have hBridge1 : q11EdgeS001G012082F01LogP1 = N3.frac (688938106497063423049) (1151895607863883431382089) := rfl
  have hBridge2 : q11EdgeS001G012082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt4 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge8 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge10 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (688938106497063423049 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1 * 1151895607863883431382089 := rfl
  have hBridge15 : (q11EdgeS001G012082F01LogP0 * (q11EdgeS001G012082F01LogY ^ 2)) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (688938106497063423049 : Int) * 1151895607863883431382089 = (688938106497063423049 : Int) * 1151895607863883431382089 := rfl
  have hBridge19 : (q11EdgeS001G012082F01LogP0 * (q11EdgeS001G012082F01LogY ^ 2)) = q11EdgeS001G012082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F01LogY ^ 2) 0 q11EdgeS001G012082F01LogP0 q11EdgeS001G012082F01LogP1 q11EdgeS001G012082F01LogP0_exact hBridge19
theorem q11EdgeS001G012082F01LogP2_exact : (q11EdgeS001G012082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082F01LogP2 := by
  have hBridge1 : q11EdgeS001G012082F01LogP2 = N3.frac (474635714583759102721581656921189144456401) (1326863491416105508884523098182538473680710003921) := rfl
  have hBridge2 : q11EdgeS001G012082F01LogP1 = N3.frac (688938106497063423049) (1151895607863883431382089) := rfl
  have hBridge3 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt4 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge8 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge10 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge9.trans hBridge8
  have hInt11 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1326863491416105508884523098182538473680710003921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (688938106497063423049 : Int) * (688938106497063423049 : Int) * (1326863491416105508884523098182538473680710003921 : Int) = (474635714583759102721581656921189144456401 : Int) * 1151895607863883431382089 * 1151895607863883431382089 := rfl
  have hBridge15 : (q11EdgeS001G012082F01LogP1 * (q11EdgeS001G012082F01LogY ^ 2)) = N3.frac (474635714583759102721581656921189144456401) (1326863491416105508884523098182538473680710003921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1326863491416105508884523098182538473680710003921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1326863491416105508884523098182538473680710003921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (474635714583759102721581656921189144456401 : Int) * 1326863491416105508884523098182538473680710003921 = (474635714583759102721581656921189144456401 : Int) * 1326863491416105508884523098182538473680710003921 := rfl
  have hBridge19 : (q11EdgeS001G012082F01LogP1 * (q11EdgeS001G012082F01LogY ^ 2)) = q11EdgeS001G012082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F01LogY ^ 2) 1 q11EdgeS001G012082F01LogP1 q11EdgeS001G012082F01LogP2 q11EdgeS001G012082F01LogP1_exact hBridge19
theorem q11EdgeS001G012082F01LogP3_exact : (q11EdgeS001G012082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082F01LogP3 := by
  have hBridge1 : q11EdgeS001G012082F01LogP3 = N3.frac (326994630481215627581577381864428030846168723079584423398986649) (1528408227997149530672745847331346886582154721151815574620485737639170969) := rfl
  have hBridge2 : q11EdgeS001G012082F01LogP2 = N3.frac (474635714583759102721581656921189144456401) (1326863491416105508884523098182538473680710003921) := rfl
  have hBridge3 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt4 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge8 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge10 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge9.trans hBridge8
  have hInt11 : (1326863491416105508884523098182538473680710003921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1528408227997149530672745847331346886582154721151815574620485737639170969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (474635714583759102721581656921189144456401 : Int) * (688938106497063423049 : Int) * (1528408227997149530672745847331346886582154721151815574620485737639170969 : Int) = (326994630481215627581577381864428030846168723079584423398986649 : Int) * 1326863491416105508884523098182538473680710003921 * 1151895607863883431382089 := rfl
  have hBridge15 : (q11EdgeS001G012082F01LogP2 * (q11EdgeS001G012082F01LogY ^ 2)) = N3.frac (326994630481215627581577381864428030846168723079584423398986649) (1528408227997149530672745847331346886582154721151815574620485737639170969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1528408227997149530672745847331346886582154721151815574620485737639170969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1528408227997149530672745847331346886582154721151815574620485737639170969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (326994630481215627581577381864428030846168723079584423398986649 : Int) * 1528408227997149530672745847331346886582154721151815574620485737639170969 = (326994630481215627581577381864428030846168723079584423398986649 : Int) * 1528408227997149530672745847331346886582154721151815574620485737639170969 := rfl
  have hBridge19 : (q11EdgeS001G012082F01LogP2 * (q11EdgeS001G012082F01LogY ^ 2)) = q11EdgeS001G012082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F01LogY ^ 2) 2 q11EdgeS001G012082F01LogP2 q11EdgeS001G012082F01LogP3 q11EdgeS001G012082F01LogP2_exact hBridge19
theorem q11EdgeS001G012082F01LogP4_exact : (q11EdgeS001G012082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082F01LogP4 := by
  have hBridge1 : q11EdgeS001G012082F01LogP4 = N3.frac (225279061558435633389289195894489427264877068095790565364539546624428029229789872801) (1760566724852937497458843462373285439855936198181833024908285839125273393322492814704127835374241) := rfl
  have hBridge2 : q11EdgeS001G012082F01LogP3 = N3.frac (326994630481215627581577381864428030846168723079584423398986649) (1528408227997149530672745847331346886582154721151815574620485737639170969) := rfl
  have hBridge3 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt4 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge8 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge10 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge9.trans hBridge8
  have hInt11 : (1528408227997149530672745847331346886582154721151815574620485737639170969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1760566724852937497458843462373285439855936198181833024908285839125273393322492814704127835374241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (326994630481215627581577381864428030846168723079584423398986649 : Int) * (688938106497063423049 : Int) * (1760566724852937497458843462373285439855936198181833024908285839125273393322492814704127835374241 : Int) = (225279061558435633389289195894489427264877068095790565364539546624428029229789872801 : Int) * 1528408227997149530672745847331346886582154721151815574620485737639170969 * 1151895607863883431382089 := rfl
  have hBridge15 : (q11EdgeS001G012082F01LogP3 * (q11EdgeS001G012082F01LogY ^ 2)) = N3.frac (225279061558435633389289195894489427264877068095790565364539546624428029229789872801) (1760566724852937497458843462373285439855936198181833024908285839125273393322492814704127835374241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1760566724852937497458843462373285439855936198181833024908285839125273393322492814704127835374241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1760566724852937497458843462373285439855936198181833024908285839125273393322492814704127835374241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (225279061558435633389289195894489427264877068095790565364539546624428029229789872801 : Int) * 1760566724852937497458843462373285439855936198181833024908285839125273393322492814704127835374241 = (225279061558435633389289195894489427264877068095790565364539546624428029229789872801 : Int) * 1760566724852937497458843462373285439855936198181833024908285839125273393322492814704127835374241 := rfl
  have hBridge19 : (q11EdgeS001G012082F01LogP3 * (q11EdgeS001G012082F01LogY ^ 2)) = q11EdgeS001G012082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F01LogY ^ 2) 3 q11EdgeS001G012082F01LogP3 q11EdgeS001G012082F01LogP4 q11EdgeS001G012082F01LogP3_exact hBridge19
theorem q11EdgeS001G012082F01LogP5_exact : (q11EdgeS001G012082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082F01LogP5 := by
  have hBridge1 : q11EdgeS001G012082F01LogP5 = N3.frac (155203330103504035069629663779829047141196799769166283752791801461429147357752803156202236083459361590249) (2027989077709400847811497242674090799360620887777771417630908717442687974128599853368734026154654570222474984591179369449) := rfl
  have hBridge2 : q11EdgeS001G012082F01LogP4 = N3.frac (225279061558435633389289195894489427264877068095790565364539546624428029229789872801) (1760566724852937497458843462373285439855936198181833024908285839125273393322492814704127835374241) := rfl
  have hBridge3 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt4 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge8 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge10 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge9.trans hBridge8
  have hInt11 : (1760566724852937497458843462373285439855936198181833024908285839125273393322492814704127835374241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2027989077709400847811497242674090799360620887777771417630908717442687974128599853368734026154654570222474984591179369449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (225279061558435633389289195894489427264877068095790565364539546624428029229789872801 : Int) * (688938106497063423049 : Int) * (2027989077709400847811497242674090799360620887777771417630908717442687974128599853368734026154654570222474984591179369449 : Int) = (155203330103504035069629663779829047141196799769166283752791801461429147357752803156202236083459361590249 : Int) * 1760566724852937497458843462373285439855936198181833024908285839125273393322492814704127835374241 * 1151895607863883431382089 := rfl
  have hBridge15 : (q11EdgeS001G012082F01LogP4 * (q11EdgeS001G012082F01LogY ^ 2)) = N3.frac (155203330103504035069629663779829047141196799769166283752791801461429147357752803156202236083459361590249) (2027989077709400847811497242674090799360620887777771417630908717442687974128599853368734026154654570222474984591179369449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2027989077709400847811497242674090799360620887777771417630908717442687974128599853368734026154654570222474984591179369449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2027989077709400847811497242674090799360620887777771417630908717442687974128599853368734026154654570222474984591179369449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (155203330103504035069629663779829047141196799769166283752791801461429147357752803156202236083459361590249 : Int) * 2027989077709400847811497242674090799360620887777771417630908717442687974128599853368734026154654570222474984591179369449 = (155203330103504035069629663779829047141196799769166283752791801461429147357752803156202236083459361590249 : Int) * 2027989077709400847811497242674090799360620887777771417630908717442687974128599853368734026154654570222474984591179369449 := rfl
  have hBridge19 : (q11EdgeS001G012082F01LogP4 * (q11EdgeS001G012082F01LogY ^ 2)) = q11EdgeS001G012082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F01LogY ^ 2) 4 q11EdgeS001G012082F01LogP4 q11EdgeS001G012082F01LogP5 q11EdgeS001G012082F01LogP4_exact hBridge19
theorem q11EdgeS001G012082F01LogP6_exact : (q11EdgeS001G012082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082F01LogP6 := by
  have hBridge1 : q11EdgeS001G012082F01LogP6 = N3.frac (106925488363546752414079861826986086480393635858273925647533001958206155378486293351850832825500325004507627649927400080249201) (2336031711409386622453134382003510464290397953936941346479833511227080769333838938047902157780071150056474889481000139699368520946477833612398961) := rfl
  have hBridge2 : q11EdgeS001G012082F01LogP5 = N3.frac (155203330103504035069629663779829047141196799769166283752791801461429147357752803156202236083459361590249) (2027989077709400847811497242674090799360620887777771417630908717442687974128599853368734026154654570222474984591179369449) := rfl
  have hBridge3 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hInt4 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge8 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge10 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge9.trans hBridge8
  have hInt11 : (2027989077709400847811497242674090799360620887777771417630908717442687974128599853368734026154654570222474984591179369449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2336031711409386622453134382003510464290397953936941346479833511227080769333838938047902157780071150056474889481000139699368520946477833612398961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (155203330103504035069629663779829047141196799769166283752791801461429147357752803156202236083459361590249 : Int) * (688938106497063423049 : Int) * (2336031711409386622453134382003510464290397953936941346479833511227080769333838938047902157780071150056474889481000139699368520946477833612398961 : Int) = (106925488363546752414079861826986086480393635858273925647533001958206155378486293351850832825500325004507627649927400080249201 : Int) * 2027989077709400847811497242674090799360620887777771417630908717442687974128599853368734026154654570222474984591179369449 * 1151895607863883431382089 := rfl
  have hBridge15 : (q11EdgeS001G012082F01LogP5 * (q11EdgeS001G012082F01LogY ^ 2)) = N3.frac (106925488363546752414079861826986086480393635858273925647533001958206155378486293351850832825500325004507627649927400080249201) (2336031711409386622453134382003510464290397953936941346479833511227080769333838938047902157780071150056474889481000139699368520946477833612398961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2336031711409386622453134382003510464290397953936941346479833511227080769333838938047902157780071150056474889481000139699368520946477833612398961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2336031711409386622453134382003510464290397953936941346479833511227080769333838938047902157780071150056474889481000139699368520946477833612398961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106925488363546752414079861826986086480393635858273925647533001958206155378486293351850832825500325004507627649927400080249201 : Int) * 2336031711409386622453134382003510464290397953936941346479833511227080769333838938047902157780071150056474889481000139699368520946477833612398961 = (106925488363546752414079861826986086480393635858273925647533001958206155378486293351850832825500325004507627649927400080249201 : Int) * 2336031711409386622453134382003510464290397953936941346479833511227080769333838938047902157780071150056474889481000139699368520946477833612398961 := rfl
  have hBridge19 : (q11EdgeS001G012082F01LogP5 * (q11EdgeS001G012082F01LogY ^ 2)) = q11EdgeS001G012082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F01LogY ^ 2) 5 q11EdgeS001G012082F01LogP5 q11EdgeS001G012082F01LogP6 q11EdgeS001G012082F01LogP5_exact hBridge19
def q11EdgeS001G012082F01LogPositive : QI := ⟨((1497351867091 : Rat) / 549755813888), ((374337966773 : Rat) / 137438953472)⟩
theorem q11EdgeS001G012082F01LogPositive_exact : logPos q11EdgeS001G012082F01LogArgument q11EdgeS001G012082F01LogK = q11EdgeS001G012082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082F01LogArgument q11EdgeS001G012082F01LogK q11EdgeS001G012082F01LogDown q11EdgeS001G012082F01LogUp q11EdgeS001G012082F01LogY q11EdgeS001G012082F01LogH0 q11EdgeS001G012082F01LogP6 q11EdgeS001G012082F01LogPositive
    q11EdgeS001G012082F01LogDown_exact q11EdgeS001G012082F01LogUp_exact q11EdgeS001G012082F01LogY_exact q11EdgeS001G012082F01LogH0_exact q11EdgeS001G012082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F01LogDown = N3.frac (523508183395) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G012082F01LogUp = N3.frac (1047016366791) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082F01LogY = N3.frac (-26247630493) (1073263997283) := rfl
  have hBridge7 : q11EdgeS001G012082F01LogH0 = N3.frac (37187214717169594453970781675005700024061432838679419034941256763813067094410175086158653793237936594629084131483216983868) (37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565) := rfl
  have hBridge8 : q11EdgeS001G012082F01LogP6 = N3.frac (106925488363546752414079861826986086480393635858273925647533001958206155378486293351850832825500325004507627649927400080249201) (2336031711409386622453134382003510464290397953936941346479833511227080769333838938047902157780071150056474889481000139699368520946477833612398961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (523508183395 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523508183394 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1073263997283 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1073263997282 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26247630493 : Int) * 1 < (0 : Int) * 1073263997283 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26247630492 rfl
  have hBridge16 : q11EdgeS001G012082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G012082F01LogY) = N3.frac (26247630493) (1073263997283) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26247630493) (1073263997283))
  have hInt18 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26247630493 : Int) * (37187214717169594453970781675005700024061432838679419034941256763813067094410175086158653793237936594629084131483216983868 : Int) * (39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895 : Int) = (-976076270960119018042487174023925227900365698281793468913048763497602358819095421440926783539222181765586928674181307423509205886924 : Int) * 1073263997283 * 37179799758005682209877449449024997988278049609259142656566659819782612859024330645093457146168667120745374717504955106565 := rfl
  have hBridge22 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogH0) = N3.frac (-976076270960119018042487174023925227900365698281793468913048763497602358819095421440926783539222181765586928674181307423509205886924) (39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-976076270960119018042487174023925227900365698281793468913048763497602358819095421440926783539222181765586928674181307423509205886924 : Int) * (39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895 : Int) = (-1952152541920238036084974348047850455800731396563586937826097526995204717638190842881853567078444363531173857348362614847018411773848 : Int) * 1 * 39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogH0)) = N3.frac (-1952152541920238036084974348047850455800731396563586937826097526995204717638190842881853567078444363531173857348362614847018411773848) (39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2336031711409386622453134382003510464290397953936941346479833511227080769333838938047902157780071150056474889481000139699368520946477833612398961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2507178732367085764061237366161449539042631738157166176441662395207913964814334863725003266791520120105759151080493859214425676701916314202597484553816022963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26247630493 : Int) * (106925488363546752414079861826986086480393635858273925647533001958206155378486293351850832825500325004507627649927400080249201 : Int) * (2507178732367085764061237366161449539042631738157166176441662395207913964814334863725003266791520120105759151080493859214425676701916314202597484553816022963 : Int) = (2806540708849946408294923943827226693789515043196768917173001992422040595492652789564583097658047678569724769955324355582559575206486093 : Int) * 1073263997283 * 2336031711409386622453134382003510464290397953936941346479833511227080769333838938047902157780071150056474889481000139699368520946477833612398961 := rfl
  have hBridge32 : ((-q11EdgeS001G012082F01LogY) * q11EdgeS001G012082F01LogP6) = N3.frac (2806540708849946408294923943827226693789515043196768917173001992422040595492652789564583097658047678569724769955324355582559575206486093) (2507178732367085764061237366161449539042631738157166176441662395207913964814334863725003266791520120105759151080493859214425676701916314202597484553816022963) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1073263997283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26247630493 : Int) * (-26247630493 : Int) * (1151895607863883431382089 : Int) = (688938106497063423049 : Int) * 1073263997283 * 1073263997283 := rfl
  have hBridge37 : (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) = N3.frac (688938106497063423049) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G012082F01LogY ^ 2) = (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogY) := pow_two q11EdgeS001G012082F01LogY
  have hBridge39 : (q11EdgeS001G012082F01LogY ^ 2) = N3.frac (688938106497063423049) (1151895607863883431382089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1151895607863883431382089 - (688938106497063423049 : Int) * 1) * (1151895607863883431382089 : Int) = (1151206669757386367959040 : Int) * 1 * 1151895607863883431382089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G012082F01LogY ^ 2)) = N3.frac (1151206669757386367959040) (1151895607863883431382089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2507178732367085764061237366161449539042631738157166176441662395207913964814334863725003266791520120105759151080493859214425676701916314202597484553816022963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1151895607863883431382089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2505679211961994682771124932722069773936458338799729987251866264724947419346591479566865822344032935928364377319202097442027017111814474219916633392734535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1151206669757386367959040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2806540708849946408294923943827226693789515043196768917173001992422040595492652789564583097658047678569724769955324355582559575206486093 : Int) * 1151895607863883431382089 * (2505679211961994682771124932722069773936458338799729987251866264724947419346591479566865822344032935928364377319202097442027017111814474219916633392734535680 : Int) = (2806540708849946408294923943827226693789515043196768917173001992422040595492652789564583097658047678569724769955324355582559575206486093 : Int) * 2507178732367085764061237366161449539042631738157166176441662395207913964814334863725003266791520120105759151080493859214425676701916314202597484553816022963 * (1151206669757386367959040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G012082F01LogY) * q11EdgeS001G012082F01LogP6) / ((1 : Rat) - (q11EdgeS001G012082F01LogY ^ 2))) = N3.frac (2806540708849946408294923943827226693789515043196768917173001992422040595492652789564583097658047678569724769955324355582559575206486093) (2505679211961994682771124932722069773936458338799729987251866264724947419346591479566865822344032935928364377319202097442027017111814474219916633392734535680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2505679211961994682771124932722069773936458338799729987251866264724947419346591479566865822344032935928364377319202097442027017111814474219916633392734535680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1252839605980997341385562466361034886968229169399864993625933132362473709673295739783432911172016467964182188659601048721013508555907237109958316696367267840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2806540708849946408294923943827226693789515043196768917173001992422040595492652789564583097658047678569724769955324355582559575206486093 : Int) * (1252839605980997341385562466361034886968229169399864993625933132362473709673295739783432911172016467964182188659601048721013508555907237109958316696367267840 : Int) = (2806540708849946408294923943827226693789515043196768917173001992422040595492652789564583097658047678569724769955324355582559575206486093 : Int) * 1 * 2505679211961994682771124932722069773936458338799729987251866264724947419346591479566865822344032935928364377319202097442027017111814474219916633392734535680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G012082F01LogY) * q11EdgeS001G012082F01LogP6) / ((1 : Rat) - (q11EdgeS001G012082F01LogY ^ 2)))) = N3.frac (2806540708849946408294923943827226693789515043196768917173001992422040595492652789564583097658047678569724769955324355582559575206486093) (1252839605980997341385562466361034886968229169399864993625933132362473709673295739783432911172016467964182188659601048721013508555907237109958316696367267840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G012082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G012082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G012082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G012082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1047016366791 : Int) * 549755813888 - (523508183395 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G012082F01LogUp - q11EdgeS001G012082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1047016366790 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (523508183395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1047016366790 : Int) = (1 : Int) * 1099511627776 * (523508183395 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G012082F01LogUp - q11EdgeS001G012082F01LogDown) / q11EdgeS001G012082F01LogDown) = N3.frac (1) (1047016366790) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1252839605980997341385562466361034886968229169399864993625933132362473709673295739783432911172016467964182188659601048721013508555907237109958316696367267840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1952152541920238036084974348047850455800731396563586937826097526995204717638190842881853567078444363531173857348362614847018411773848 : Int) * 1252839605980997341385562466361034886968229169399864993625933132362473709673295739783432911172016467964182188659601048721013508555907237109958316696367267840 - (2806540708849946408294923943827226693789515043196768917173001992422040595492652789564583097658047678569724769955324355582559575206486093 : Int) * 39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895) * (13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240 : Int) = (-674199307992724145021510482965972796505918318311611142102871666238282208861904120083558142805068008723858721910829736435933652712154314474618545314613502799 : Int) * 39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895 * 1252839605980997341385562466361034886968229169399864993625933132362473709673295739783432911172016467964182188659601048721013508555907237109958316696367267840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082F01LogY) * q11EdgeS001G012082F01LogP6) / ((1 : Rat) - (q11EdgeS001G012082F01LogY ^ 2))))) = N3.frac (-674199307992724145021510482965972796505918318311611142102871666238282208861904120083558142805068008723858721910829736435933652712154314474618545314613502799) (13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G012082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1314281050280663562320822442052019477524807058658458226192976422880860405579209626924301340378969301949119956517754701226343974505899391957239292493824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-674199307992724145021510482965972796505918318311611142102871666238282208861904120083558142805068008723858721910829736435933652712154314474618545314613502799 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240) * (1314281050280663562320822442052019477524807058658458226192976422880860405579209626924301340378969301949119956517754701226343974505899391957239292493824000000000000000000000 : Int) = (3579664161444469864361741096435085157183784436947352138787096518423117523356313781689823008470363099103826524841493828553439050234316156505283620512716877427511566366553057 : Int) * 13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082F01LogY) * q11EdgeS001G012082F01LogP6) / ((1 : Rat) - (q11EdgeS001G012082F01LogY ^ 2))))) + ((q11EdgeS001G012082F01LogK : Rat) * L2.lo)) = N3.frac (3579664161444469864361741096435085157183784436947352138787096518423117523356313781689823008470363099103826524841493828553439050234316156505283620512716877427511566366553057) (1314281050280663562320822442052019477524807058658458226192976422880860405579209626924301340378969301949119956517754701226343974505899391957239292493824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1252839605980997341385562466361034886968229169399864993625933132362473709673295739783432911172016467964182188659601048721013508555907237109958316696367267840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1952152541920238036084974348047850455800731396563586937826097526995204717638190842881853567078444363531173857348362614847018411773848 : Int) * 1252839605980997341385562466361034886968229169399864993625933132362473709673295739783432911172016467964182188659601048721013508555907237109958316696367267840 + (2806540708849946408294923943827226693789515043196768917173001992422040595492652789564583097658047678569724769955324355582559575206486093 : Int) * 39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895) * (13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240 : Int) = (-674199307992724144959766587371273975523429991547412154839502335287953292684098076250273249704229647353437893762352687507399707773137178651802234660070808753 : Int) * 39903740506458694568800472341221335287890333101680443695800268986927551477178530067506477827806645282539395283743055030031415135462895 * 1252839605980997341385562466361034886968229169399864993625933132362473709673295739783432911172016467964182188659601048721013508555907237109958316696367267840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F01LogY) * q11EdgeS001G012082F01LogP6) / ((1 : Rat) - (q11EdgeS001G012082F01LogY ^ 2))))) = N3.frac (-674199307992724144959766587371273975523429991547412154839502335287953292684098076250273249704229647353437893762352687507399707773137178651802234660070808753) (13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1047016366790 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-674199307992724144959766587371273975523429991547412154839502335287953292684098076250273249704229647353437893762352687507399707773137178651802234660070808753 : Int) * 1047016366790 + (1 : Int) * 13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240) * (13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240 : Int) = (-674199307979561756956184335599279030193133810727525583920621279417266711345459467473376870031144745372875052605234270925617200625275682905799351292660997297 : Int) * 13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240 * 1047016366790 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F01LogY) * q11EdgeS001G012082F01LogP6) / ((1 : Rat) - (q11EdgeS001G012082F01LogY ^ 2))))) + ((q11EdgeS001G012082F01LogUp - q11EdgeS001G012082F01LogDown) / q11EdgeS001G012082F01LogDown)) = N3.frac (-674199307979561756956184335599279030193133810727525583920621279417266711345459467473376870031144745372875052605234270925617200625275682905799351292660997297) (13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G012082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1314281050280663562320822442052019477524807058658458226192976422880860405579209626924301340378969301949119956517754701226343974505899391957239292493824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-674199307979561756956184335599279030193133810727525583920621279417266711345459467473376870031144745372875052605234270925617200625275682905799351292660997297 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240) * (1314281050280663562320822442052019477524807058658458226192976422880860405579209626924301340378969301949119956517754701226343974505899391957239292493824000000000000000000000 : Int) = (3579664161445725127511045590342046374046820521704582048036292806558132015127628947250939238099836620899238084651861812381100609185493856329859405996879439219392952735747103 : Int) * 13781235665790970755241187129971383756650520863398514929885264455987210806406253137617762022892181147606004075255611535931148594114979608209541483660039946240 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F01LogY) * q11EdgeS001G012082F01LogP6) / ((1 : Rat) - (q11EdgeS001G012082F01LogY ^ 2))))) + ((q11EdgeS001G012082F01LogUp - q11EdgeS001G012082F01LogDown) / q11EdgeS001G012082F01LogDown)) + ((q11EdgeS001G012082F01LogK : Rat) * L2.hi)) = N3.frac (3579664161445725127511045590342046374046820521704582048036292806558132015127628947250939238099836620899238084651861812381100609185493856329859405996879439219392952735747103) (1314281050280663562320822442052019477524807058658458226192976422880860405579209626924301340378969301949119956517754701226343974505899391957239292493824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1314281050280663562320822442052019477524807058658458226192976422880860405579209626924301340378969301949119956517754701226343974505899391957239292493824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2994703734182 : Int) * 1314281050280663562320822442052019477524807058658458226192976422880860405579209626924301340378969301949119956517754701226343974505899391957239292493824000000000000000000000 ≤ (3579664161444469864361741096435085157183784436947352138787096518423117523356313781689823008470363099103826524841493828553439050234316156505283620512716877427511566366553057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1075050766766442732244435854583325156322021191913063933826918128920168618431288502259179382036884406418706675432002281524073970592598235497541635859145780756205584338911232 rfl
  have hInt115 : (3579664161444469864361741096435085157183784436947352138787096518423117523356313781689823008470363099103826524841493828553439050234316156505283620512716877427511566366553057 : Int) * 1099511627776 < ((2994703734182 : Int)+1) * 1314281050280663562320822442052019477524807058658458226192976422880860405579209626924301340378969301949119956517754701226343974505899391957239292493824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239230283514220830076386587468694321202785866745394292366058293960691787147921124665121958342084895530413281085752419702270003913301156459697656634678219243794415661088767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082F01LogY) * q11EdgeS001G012082F01LogP6) / ((1 : Rat) - (q11EdgeS001G012082F01LogY ^ 2))))) + ((q11EdgeS001G012082F01LogK : Rat) * L2.lo))) = N3.frac (2994703734182) 1099511627776 := root129_rdn_cert (2994703734182 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1314281050280663562320822442052019477524807058658458226192976422880860405579209626924301340378969301949119956517754701226343974505899391957239292493824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2994703734184 : Int)-1) * 1314281050280663562320822442052019477524807058658458226192976422880860405579209626924301340378969301949119956517754701226343974505899391957239292493824000000000000000000000 < (3579664161445725127511045590342046374046820521704582048036292806558132015127628947250939238099836620899238084651861812381100609185493856329859405996879439219392952735747103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1140946145064791387838414863309851675644973436511174494700840814867403443269920926769111336822293279414470498821651318328906042437530389905672927355008249064329603006332927 rfl
  have hInt119 : (3579664161445725127511045590342046374046820521704582048036292806558132015127628947250939238099836620899238084651861812381100609185493856329859405996879439219392952735747103 : Int) * 1099511627776 ≤ (2994703734184 : Int) * 1314281050280663562320822442052019477524807058658458226192976422880860405579209626924301340378969301949119956517754701226343974505899391957239292493824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173334905215872174482407578742167801879833622147283731492135608013456962309288700155190003556676022534649457696103382897437932068369002051566365138815750935670396993667072 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F01LogY) * q11EdgeS001G012082F01LogP6) / ((1 : Rat) - (q11EdgeS001G012082F01LogY ^ 2))))) + ((q11EdgeS001G012082F01LogUp - q11EdgeS001G012082F01LogDown) / q11EdgeS001G012082F01LogDown)) + ((q11EdgeS001G012082F01LogK : Rat) * L2.hi))) = N3.frac (2994703734184) 1099511627776 := root129_rup_cert (2994703734184 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G012082F01LogPositive.lo = N3.frac (1497351867091) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G012082F01LogPositive.hi = N3.frac (374337966773) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2994703734182 : Int) * 549755813888 = (1497351867091 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082F01LogY) * q11EdgeS001G012082F01LogP6) / ((1 : Rat) - (q11EdgeS001G012082F01LogY ^ 2))))) + ((q11EdgeS001G012082F01LogK : Rat) * L2.lo))) = q11EdgeS001G012082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2994703734184 : Int) * 137438953472 = (374337966773 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G012082F01LogY * q11EdgeS001G012082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F01LogY) * q11EdgeS001G012082F01LogP6) / ((1 : Rat) - (q11EdgeS001G012082F01LogY ^ 2))))) + ((q11EdgeS001G012082F01LogUp - q11EdgeS001G012082F01LogDown) / q11EdgeS001G012082F01LogDown)) + ((q11EdgeS001G012082F01LogK : Rat) * L2.hi))) = q11EdgeS001G012082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G012082F01LogValue : QI := ⟨((1497351867091 : Rat) / 549755813888), ((374337966773 : Rat) / 137438953472)⟩
theorem q11EdgeS001G012082F01LogValue_exact : logI q11EdgeS001G012082F01LogArgument = q11EdgeS001G012082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082F01LogArgument q11EdgeS001G012082F01LogK q11EdgeS001G012082F01LogPositive q11EdgeS001G012082F01LogValue q11EdgeS001G012082F01LogK_exact q11EdgeS001G012082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F01LogArgument = N3.frac (382139888970596765202159286031630248168998841) (25081225129749536167070217430032246025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt7 : (0 : Int) * 25081225129749536167070217430032246025000000 < (382139888970596765202159286031630248168998841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382139888970596765202159286031630248168998840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082F01LogPositive.lo = N3.frac (1497351867091) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G012082F01LogPositive.hi = N3.frac (374337966773) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G012082F01LogValue.lo = N3.frac (1497351867091) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G012082F01LogValue.hi = N3.frac (374337966773) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1497351867091 : Int) * 549755813888 = (1497351867091 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G012082F01LogPositive.lo = q11EdgeS001G012082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (374337966773 : Int) * 137438953472 = (374337966773 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G012082F01LogPositive.hi = q11EdgeS001G012082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082F01AtanMagnitude : Rat := ((19542954877116227475221 : Rat) / 461306450850000000000)
def q11EdgeS001G012082F01AtanReduced : Rat := ((461306450850000000000 : Rat) / 19542954877116227475221)
def q11EdgeS001G012082F01AtanRatio : Rat := ((461306450850000000000 : Rat) / 19542954877116227475221)
def q11EdgeS001G012082F01AtanDown : Rat := ((12976845361 : Rat) / 549755813888)
def q11EdgeS001G012082F01AtanUp : Rat := ((25953690723 : Rat) / 1099511627776)
def q11EdgeS001G012082F01AtanIndex : Nat := 0
theorem q11EdgeS001G012082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082F01AtanArgument = q11EdgeS001G012082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082F01AtanArgument = N3.frac (19542954877116227475221) (461306450850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt5 : (0 : Int) * 461306450850000000000 ≤ (19542954877116227475221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19542954877116227475221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082F01AtanMagnitude = N3.frac (19542954877116227475221) (461306450850000000000) := rfl
  have hInt8 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19542954877116227475221 : Int) * 461306450850000000000 = (19542954877116227475221 : Int) * 461306450850000000000 := rfl
  have hBridge11 : q11EdgeS001G012082F01AtanArgument = q11EdgeS001G012082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082F01AtanMagnitude = q11EdgeS001G012082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G012082F01AtanMagnitude = N3.frac (19542954877116227475221) (461306450850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt5 : (1 : Int) * 461306450850000000000 < (19542954877116227475221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19081648426266227475220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19542954877116227475221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19542954877116227475221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 461306450850000000000 * (19542954877116227475221 : Int) = (461306450850000000000 : Int) * 1 * (19542954877116227475221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082F01AtanMagnitude) = N3.frac (461306450850000000000) (19542954877116227475221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082F01AtanReduced = N3.frac (461306450850000000000) (19542954877116227475221) := rfl
  have hInt14 : (19542954877116227475221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19542954877116227475221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (461306450850000000000 : Int) * 19542954877116227475221 = (461306450850000000000 : Int) * 19542954877116227475221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082F01AtanMagnitude) = q11EdgeS001G012082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082F01AtanIndex_exact : atIdx q11EdgeS001G012082F01AtanReduced = q11EdgeS001G012082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G012082F01AtanReduced = N3.frac (461306450850000000000) (19542954877116227475221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19542954877116227475221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19542954877116227475220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (461306450850000000000 : Int) * 8 < (1 : Int) * 19542954877116227475221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15852503270316227475220 rfl
  have hBridge13 : q11EdgeS001G012082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082F01AtanIndex]
theorem q11EdgeS001G012082F01AtanRatio_exact : (q11EdgeS001G012082F01AtanReduced - (q11EdgeS001G012082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082F01AtanReduced * ((q11EdgeS001G012082F01AtanIndex : Rat) / 4)) = q11EdgeS001G012082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G012082F01AtanReduced = N3.frac (461306450850000000000) (19542954877116227475221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19542954877116227475221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19542954877116227475221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((461306450850000000000 : Int) * 1 - (0 : Int) * 19542954877116227475221) * (19542954877116227475221 : Int) = (461306450850000000000 : Int) * 19542954877116227475221 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082F01AtanReduced - ((q11EdgeS001G012082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (461306450850000000000) (19542954877116227475221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19542954877116227475221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (461306450850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19542954877116227475221 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082F01AtanReduced * ((q11EdgeS001G012082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082F01AtanReduced * ((q11EdgeS001G012082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19542954877116227475221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19542954877116227475221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (461306450850000000000 : Int) * 1 * (19542954877116227475221 : Int) = (461306450850000000000 : Int) * 19542954877116227475221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082F01AtanReduced - ((q11EdgeS001G012082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082F01AtanReduced * ((q11EdgeS001G012082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (461306450850000000000) (19542954877116227475221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082F01AtanRatio = N3.frac (461306450850000000000) (19542954877116227475221) := rfl
  have hInt35 : (19542954877116227475221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19542954877116227475221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (461306450850000000000 : Int) * 19542954877116227475221 = (461306450850000000000 : Int) * 19542954877116227475221 := rfl
  have hBridge38 : ((q11EdgeS001G012082F01AtanReduced - ((q11EdgeS001G012082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082F01AtanReduced * ((q11EdgeS001G012082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082F01AtanDown_exact : rdn q11EdgeS001G012082F01AtanRatio = q11EdgeS001G012082F01AtanDown := by
  have hBridge1 : q11EdgeS001G012082F01AtanRatio = N3.frac (461306450850000000000) (19542954877116227475221) := rfl
  have hInt2 : 0 < (19542954877116227475221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25953690722 : Int) * 19542954877116227475221 ≤ (461306450850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2976755670315247400438 rfl
  have hInt4 : (461306450850000000000 : Int) * 1099511627776 < ((25953690722 : Int)+1) * 19542954877116227475221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16566199206800980074782 rfl
  have hBridge5 : (rdn q11EdgeS001G012082F01AtanRatio) = N3.frac (25953690722) 1099511627776 := root129_rdn_cert (25953690722 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25953690722 : Int) * 549755813888 = (12976845361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082F01AtanRatio) = q11EdgeS001G012082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082F01AtanUp_exact : rup q11EdgeS001G012082F01AtanRatio = q11EdgeS001G012082F01AtanUp := by
  have hBridge1 : q11EdgeS001G012082F01AtanRatio = N3.frac (461306450850000000000) (19542954877116227475221) := rfl
  have hInt2 : 0 < (19542954877116227475221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25953690723 : Int)-1) * 19542954877116227475221 < (461306450850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2976755670315247400437 rfl
  have hInt4 : (461306450850000000000 : Int) * 1099511627776 ≤ (25953690723 : Int) * 19542954877116227475221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16566199206800980074783 rfl
  have hBridge5 : (rup q11EdgeS001G012082F01AtanRatio) = N3.frac (25953690723) 1099511627776 := root129_rup_cert (25953690723 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082F01AtanUp = N3.frac (25953690723) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25953690723 : Int) * 1099511627776 = (25953690723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082F01AtanRatio) = q11EdgeS001G012082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082F01AtanH0 : Rat := ((8736166584525954796733988094050027412995026459311669666521343826507899135405817296569879211254426600163307797653767773477 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G012082F01AtanH1 : Rat := ((9633752301458841503883664159592599744361317002849642519886577115253955814404718189545701051899323 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G012082F01AtanH2 : Rat := ((19124029997795936279593484648576060581919428344087332156090165411657014117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G012082F01AtanH3 : Rat := ((9039124227259776380024489283460291904438034723199 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G012082F01AtanH4 : Rat := ((3323030417300520465459095 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G012082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082F01AtanP1 : Rat := ((168398515523307220321 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G012082F01AtanP2 : Rat := ((28358060030453542855518893470091635343041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G012082F01AtanP3 : Rat := ((4775455212249208961590937335454669361620991624634947001136161 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G012082F01AtanP4 : Rat := ((804179568690806791946170496769859441194654326745967177906368766720634241747127681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G012082F01AtanP5 : Rat := ((135422645581705332646175854993074479181284467987798570212061078325018949883715302798614636329984805601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G012082F01AtanP6 : Rat := ((22804972484198137413075204127662019665498094607793076131900498600963712913816608927359510106908348623282732038224861817921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G012082F01AtanH6_exact : hsum (-q11EdgeS001G012082F01AtanDown ^ 2) 6 0 = q11EdgeS001G012082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12976845361 : Int) * (12976845361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01AtanDown ^ 2) = (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) := pow_two q11EdgeS001G012082F01AtanDown
  have hBridge8 : (q11EdgeS001G012082F01AtanDown ^ 2) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F01AtanDown ^ 2)) = N3.frac (-168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082F01AtanH5_exact : hsum (-q11EdgeS001G012082F01AtanDown ^ 2) 5 1 = q11EdgeS001G012082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12976845361 : Int) * (12976845361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01AtanDown ^ 2) = (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) := pow_two q11EdgeS001G012082F01AtanDown
  have hBridge8 : (q11EdgeS001G012082F01AtanDown ^ 2) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F01AtanDown ^ 2)) = N3.frac (-168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-168398515523307220321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH6)) = q11EdgeS001G012082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F01AtanDown ^ 2) 5 0 q11EdgeS001G012082F01AtanH6 q11EdgeS001G012082F01AtanH5 q11EdgeS001G012082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3bf113506d3eb633 : q11EdgeS001G012082F01AtanH4 = N3.frac (3323030417300520465459095) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanH4_exact : hsum (-q11EdgeS001G012082F01AtanDown ^ 2) 4 2 = q11EdgeS001G012082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12976845361 : Int) * (12976845361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01AtanDown ^ 2) = (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) := pow_two q11EdgeS001G012082F01AtanDown
  have hBridge8 : (q11EdgeS001G012082F01AtanDown ^ 2) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F01AtanDown ^ 2)) = N3.frac (-168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F01AtanH4 = N3.frac (3323030417300520465459095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3bf113506d3eb633
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-168398515523307220321 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-168398515523307220321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH5) = N3.frac (-168398515523307220321) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-168398515523307220321 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323030417300520465459095 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH5)) = N3.frac (3323030417300520465459095) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323030417300520465459095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323030417300520465459095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH5)) = q11EdgeS001G012082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F01AtanDown ^ 2) 4 1 q11EdgeS001G012082F01AtanH5 q11EdgeS001G012082F01AtanH4 q11EdgeS001G012082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2a1f1c569b5cd4ca : q11EdgeS001G012082F01AtanH3 = N3.frac (9039124227259776380024489283460291904438034723199) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanH3_exact : hsum (-q11EdgeS001G012082F01AtanDown ^ 2) 3 3 = q11EdgeS001G012082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12976845361 : Int) * (12976845361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01AtanDown ^ 2) = (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) := pow_two q11EdgeS001G012082F01AtanDown
  have hBridge8 : (q11EdgeS001G012082F01AtanDown ^ 2) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F01AtanDown ^ 2)) = N3.frac (-168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F01AtanH3 = N3.frac (9039124227259776380024489283460291904438034723199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2a1f1c569b5cd4ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F01AtanH4 = N3.frac (3323030417300520465459095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_3bf113506d3eb633
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-168398515523307220321 : Int) * (3323030417300520465459095 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-559593389312203765830088424529897097578269495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH4) = N3.frac (-559593389312203765830088424529897097578269495) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-559593389312203765830088424529897097578269495 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9039124227259776380024489283460291904438034723199 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH4)) = N3.frac (9039124227259776380024489283460291904438034723199) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9039124227259776380024489283460291904438034723199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9039124227259776380024489283460291904438034723199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH4)) = q11EdgeS001G012082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F01AtanDown ^ 2) 3 2 q11EdgeS001G012082F01AtanH4 q11EdgeS001G012082F01AtanH3 q11EdgeS001G012082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e37aa3f6a8eb6b98 : q11EdgeS001G012082F01AtanH2 = N3.frac (19124029997795936279593484648576060581919428344087332156090165411657014117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanH2_exact : hsum (-q11EdgeS001G012082F01AtanDown ^ 2) 2 4 = q11EdgeS001G012082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12976845361 : Int) * (12976845361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01AtanDown ^ 2) = (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) := pow_two q11EdgeS001G012082F01AtanDown
  have hBridge8 : (q11EdgeS001G012082F01AtanDown ^ 2) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F01AtanDown ^ 2)) = N3.frac (-168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F01AtanH2 = N3.frac (19124029997795936279593484648576060581919428344087332156090165411657014117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e37aa3f6a8eb6b98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F01AtanH3 = N3.frac (9039124227259776380024489283460291904438034723199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2a1f1c569b5cd4ca
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-168398515523307220321 : Int) * (9039124227259776380024489283460291904438034723199 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1522175101501307835131720331170794455009145353795874964070347342926879 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH3) = N3.frac (-1522175101501307835131720331170794455009145353795874964070347342926879) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1522175101501307835131720331170794455009145353795874964070347342926879 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19124029997795936279593484648576060581919428344087332156090165411657014117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH3)) = N3.frac (19124029997795936279593484648576060581919428344087332156090165411657014117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19124029997795936279593484648576060581919428344087332156090165411657014117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19124029997795936279593484648576060581919428344087332156090165411657014117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH3)) = q11EdgeS001G012082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F01AtanDown ^ 2) 2 3 q11EdgeS001G012082F01AtanH3 q11EdgeS001G012082F01AtanH2 q11EdgeS001G012082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3ce023c00e564b56 : q11EdgeS001G012082F01AtanH1 = N3.frac (9633752301458841503883664159592599744361317002849642519886577115253955814404718189545701051899323) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanH1_exact : hsum (-q11EdgeS001G012082F01AtanDown ^ 2) 1 5 = q11EdgeS001G012082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12976845361 : Int) * (12976845361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01AtanDown ^ 2) = (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) := pow_two q11EdgeS001G012082F01AtanDown
  have hBridge8 : (q11EdgeS001G012082F01AtanDown ^ 2) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F01AtanDown ^ 2)) = N3.frac (-168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F01AtanH1 = N3.frac (9633752301458841503883664159592599744361317002849642519886577115253955814404718189545701051899323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3ce023c00e564b56
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F01AtanH2 = N3.frac (19124029997795936279593484648576060581919428344087332156090165411657014117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e37aa3f6a8eb6b98
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-168398515523307220321 : Int) * (19124029997795936279593484648576060581919428344087332156090165411657014117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-3220458262452031922000178789559210193853791376661969522927013787699589019656167003209926271557 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH2) = N3.frac (-3220458262452031922000178789559210193853791376661969522927013787699589019656167003209926271557) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-3220458262452031922000178789559210193853791376661969522927013787699589019656167003209926271557 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9633752301458841503883664159592599744361317002849642519886577115253955814404718189545701051899323 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH2)) = N3.frac (9633752301458841503883664159592599744361317002849642519886577115253955814404718189545701051899323) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9633752301458841503883664159592599744361317002849642519886577115253955814404718189545701051899323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9633752301458841503883664159592599744361317002849642519886577115253955814404718189545701051899323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH2)) = q11EdgeS001G012082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F01AtanDown ^ 2) 1 4 q11EdgeS001G012082F01AtanH2 q11EdgeS001G012082F01AtanH1 q11EdgeS001G012082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3b8217568a4c28f2 : q11EdgeS001G012082F01AtanH0 = N3.frac (8736166584525954796733988094050027412995026459311669666521343826507899135405817296569879211254426600163307797653767773477) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanH0_exact : hsum (-q11EdgeS001G012082F01AtanDown ^ 2) 0 6 = q11EdgeS001G012082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12976845361 : Int) * (12976845361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F01AtanDown ^ 2) = (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) := pow_two q11EdgeS001G012082F01AtanDown
  have hBridge8 : (q11EdgeS001G012082F01AtanDown ^ 2) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F01AtanDown ^ 2)) = N3.frac (-168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F01AtanH0 = N3.frac (8736166584525954796733988094050027412995026459311669666521343826507899135405817296569879211254426600163307797653767773477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3b8217568a4c28f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F01AtanH1 = N3.frac (9633752301458841503883664159592599744361317002849642519886577115253955814404718189545701051899323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3ce023c00e564b56
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-168398515523307220321 : Int) * (9633752301458841503883664159592599744361317002849642519886577115253955814404718189545701051899323 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-1622309586484913381011838557820384419456521306747786562869718817632124641404128617348473428852292341970025476671742683 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH1) = N3.frac (-1622309586484913381011838557820384419456521306747786562869718817632124641404128617348473428852292341970025476671742683) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-1622309586484913381011838557820384419456521306747786562869718817632124641404128617348473428852292341970025476671742683 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736166584525954796733988094050027412995026459311669666521343826507899135405817296569879211254426600163307797653767773477 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH1)) = N3.frac (8736166584525954796733988094050027412995026459311669666521343826507899135405817296569879211254426600163307797653767773477) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736166584525954796733988094050027412995026459311669666521343826507899135405817296569879211254426600163307797653767773477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736166584525954796733988094050027412995026459311669666521343826507899135405817296569879211254426600163307797653767773477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082F01AtanDown ^ 2)) * q11EdgeS001G012082F01AtanH1)) = q11EdgeS001G012082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F01AtanDown ^ 2) 0 5 q11EdgeS001G012082F01AtanH1 q11EdgeS001G012082F01AtanH0 q11EdgeS001G012082F01AtanH1_exact hBridge33
theorem q11EdgeS001G012082F01AtanP0_exact : (q11EdgeS001G012082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G012082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_37afacd208cd7351 : q11EdgeS001G012082F01AtanP1 = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanP1_exact : (q11EdgeS001G012082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G012082F01AtanP1 = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_37afacd208cd7351
  have hBridge2 : q11EdgeS001G012082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12976845361 : Int) * (12976845361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F01AtanDown ^ 2) = (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) := pow_two q11EdgeS001G012082F01AtanDown
  have hBridge10 : (q11EdgeS001G012082F01AtanDown ^ 2) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (168398515523307220321 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F01AtanP0 * (q11EdgeS001G012082F01AtanDown ^ 2)) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (168398515523307220321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (168398515523307220321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F01AtanP0 * (q11EdgeS001G012082F01AtanDown ^ 2)) = q11EdgeS001G012082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F01AtanDown ^ 2) 0 q11EdgeS001G012082F01AtanP0 q11EdgeS001G012082F01AtanP1 q11EdgeS001G012082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0ba776bdd1ee27c8 : q11EdgeS001G012082F01AtanP2 = N3.frac (28358060030453542855518893470091635343041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanP2_exact : (q11EdgeS001G012082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G012082F01AtanP2 = N3.frac (28358060030453542855518893470091635343041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ba776bdd1ee27c8
  have hBridge2 : q11EdgeS001G012082F01AtanP1 = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_37afacd208cd7351
  have hBridge3 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12976845361 : Int) * (12976845361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F01AtanDown ^ 2) = (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) := pow_two q11EdgeS001G012082F01AtanDown
  have hBridge10 : (q11EdgeS001G012082F01AtanDown ^ 2) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (168398515523307220321 : Int) * (168398515523307220321 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (28358060030453542855518893470091635343041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F01AtanP1 * (q11EdgeS001G012082F01AtanDown ^ 2)) = N3.frac (28358060030453542855518893470091635343041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28358060030453542855518893470091635343041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (28358060030453542855518893470091635343041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F01AtanP1 * (q11EdgeS001G012082F01AtanDown ^ 2)) = q11EdgeS001G012082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F01AtanDown ^ 2) 1 q11EdgeS001G012082F01AtanP1 q11EdgeS001G012082F01AtanP2 q11EdgeS001G012082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_26777da0323c8c0f : q11EdgeS001G012082F01AtanP3 = N3.frac (4775455212249208961590937335454669361620991624634947001136161) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanP3_exact : (q11EdgeS001G012082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G012082F01AtanP3 = N3.frac (4775455212249208961590937335454669361620991624634947001136161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_26777da0323c8c0f
  have hBridge2 : q11EdgeS001G012082F01AtanP2 = N3.frac (28358060030453542855518893470091635343041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_0ba776bdd1ee27c8
  have hBridge3 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12976845361 : Int) * (12976845361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F01AtanDown ^ 2) = (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) := pow_two q11EdgeS001G012082F01AtanDown
  have hBridge10 : (q11EdgeS001G012082F01AtanDown ^ 2) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28358060030453542855518893470091635343041 : Int) * (168398515523307220321 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4775455212249208961590937335454669361620991624634947001136161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F01AtanP2 * (q11EdgeS001G012082F01AtanDown ^ 2)) = N3.frac (4775455212249208961590937335454669361620991624634947001136161) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4775455212249208961590937335454669361620991624634947001136161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4775455212249208961590937335454669361620991624634947001136161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F01AtanP2 * (q11EdgeS001G012082F01AtanDown ^ 2)) = q11EdgeS001G012082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F01AtanDown ^ 2) 2 q11EdgeS001G012082F01AtanP2 q11EdgeS001G012082F01AtanP3 q11EdgeS001G012082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a5eb460b3e8e12a9 : q11EdgeS001G012082F01AtanP4 = N3.frac (804179568690806791946170496769859441194654326745967177906368766720634241747127681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanP4_exact : (q11EdgeS001G012082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G012082F01AtanP4 = N3.frac (804179568690806791946170496769859441194654326745967177906368766720634241747127681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5eb460b3e8e12a9
  have hBridge2 : q11EdgeS001G012082F01AtanP3 = N3.frac (4775455212249208961590937335454669361620991624634947001136161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_26777da0323c8c0f
  have hBridge3 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12976845361 : Int) * (12976845361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F01AtanDown ^ 2) = (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) := pow_two q11EdgeS001G012082F01AtanDown
  have hBridge10 : (q11EdgeS001G012082F01AtanDown ^ 2) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4775455212249208961590937335454669361620991624634947001136161 : Int) * (168398515523307220321 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (804179568690806791946170496769859441194654326745967177906368766720634241747127681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F01AtanP3 * (q11EdgeS001G012082F01AtanDown ^ 2)) = N3.frac (804179568690806791946170496769859441194654326745967177906368766720634241747127681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (804179568690806791946170496769859441194654326745967177906368766720634241747127681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (804179568690806791946170496769859441194654326745967177906368766720634241747127681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F01AtanP3 * (q11EdgeS001G012082F01AtanDown ^ 2)) = q11EdgeS001G012082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F01AtanDown ^ 2) 3 q11EdgeS001G012082F01AtanP3 q11EdgeS001G012082F01AtanP4 q11EdgeS001G012082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e01db60fae0cbf9b : q11EdgeS001G012082F01AtanP5 = N3.frac (135422645581705332646175854993074479181284467987798570212061078325018949883715302798614636329984805601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanP5_exact : (q11EdgeS001G012082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G012082F01AtanP5 = N3.frac (135422645581705332646175854993074479181284467987798570212061078325018949883715302798614636329984805601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e01db60fae0cbf9b
  have hBridge2 : q11EdgeS001G012082F01AtanP4 = N3.frac (804179568690806791946170496769859441194654326745967177906368766720634241747127681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5eb460b3e8e12a9
  have hBridge3 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12976845361 : Int) * (12976845361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F01AtanDown ^ 2) = (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) := pow_two q11EdgeS001G012082F01AtanDown
  have hBridge10 : (q11EdgeS001G012082F01AtanDown ^ 2) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (804179568690806791946170496769859441194654326745967177906368766720634241747127681 : Int) * (168398515523307220321 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (135422645581705332646175854993074479181284467987798570212061078325018949883715302798614636329984805601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F01AtanP4 * (q11EdgeS001G012082F01AtanDown ^ 2)) = N3.frac (135422645581705332646175854993074479181284467987798570212061078325018949883715302798614636329984805601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135422645581705332646175854993074479181284467987798570212061078325018949883715302798614636329984805601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (135422645581705332646175854993074479181284467987798570212061078325018949883715302798614636329984805601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F01AtanP4 * (q11EdgeS001G012082F01AtanDown ^ 2)) = q11EdgeS001G012082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F01AtanDown ^ 2) 4 q11EdgeS001G012082F01AtanP4 q11EdgeS001G012082F01AtanP5 q11EdgeS001G012082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_61bbe25207b914c6 : q11EdgeS001G012082F01AtanP6 = N3.frac (22804972484198137413075204127662019665498094607793076131900498600963712913816608927359510106908348623282732038224861817921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanP6_exact : (q11EdgeS001G012082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G012082F01AtanP6 = N3.frac (22804972484198137413075204127662019665498094607793076131900498600963712913816608927359510106908348623282732038224861817921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_61bbe25207b914c6
  have hBridge2 : q11EdgeS001G012082F01AtanP5 = N3.frac (135422645581705332646175854993074479181284467987798570212061078325018949883715302798614636329984805601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e01db60fae0cbf9b
  have hBridge3 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12976845361 : Int) * (12976845361 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (168398515523307220321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F01AtanDown ^ 2) = (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanDown) := pow_two q11EdgeS001G012082F01AtanDown
  have hBridge10 : (q11EdgeS001G012082F01AtanDown ^ 2) = N3.frac (168398515523307220321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (135422645581705332646175854993074479181284467987798570212061078325018949883715302798614636329984805601 : Int) * (168398515523307220321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (22804972484198137413075204127662019665498094607793076131900498600963712913816608927359510106908348623282732038224861817921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F01AtanP5 * (q11EdgeS001G012082F01AtanDown ^ 2)) = N3.frac (22804972484198137413075204127662019665498094607793076131900498600963712913816608927359510106908348623282732038224861817921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22804972484198137413075204127662019665498094607793076131900498600963712913816608927359510106908348623282732038224861817921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (22804972484198137413075204127662019665498094607793076131900498600963712913816608927359510106908348623282732038224861817921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F01AtanP5 * (q11EdgeS001G012082F01AtanDown ^ 2)) = q11EdgeS001G012082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F01AtanDown ^ 2) 5 q11EdgeS001G012082F01AtanP5 q11EdgeS001G012082F01AtanP6 q11EdgeS001G012082F01AtanP5_exact hBridge19
def q11EdgeS001G012082F01AtanSeries : QI := ⟨((445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519 : Rat) / (45045 * 2 ^ 507)), ((445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G012082F01AtanShifted : QI := ⟨((445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519 : Rat) / (45045 * 2 ^ 507)), ((445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G012082F01AtanPositive : QI := ⟨((556967429929698114083677374788942741788763186542030053150417772184758017432382593202667758667960167440855713619945920473745371796782973589249432677749724595921720452444971 : Rat) / (859165191650390625 * 2 ^ 507)), ((556967429930025518588875372885991370933685396226496294624558499410116472315047581226730568763968453350752932172468006900386962622726792684053614902368284545973138708368597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G012082F01AtanValue : QI := ⟨((1701159954171 : Rat) / 1099511627776), ((1701159954173 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0e4ac1832d980887 : q11EdgeS001G012082F01AtanSeries.lo = N3.frac (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_531ffbfa8e55a52f : q11EdgeS001G012082F01AtanSeries.hi = N3.frac (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanSeries_exact : atser q11EdgeS001G012082F01AtanRatio = q11EdgeS001G012082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082F01AtanRatio q11EdgeS001G012082F01AtanDown q11EdgeS001G012082F01AtanUp q11EdgeS001G012082F01AtanH0 q11EdgeS001G012082F01AtanP6 q11EdgeS001G012082F01AtanSeries
    q11EdgeS001G012082F01AtanDown_exact q11EdgeS001G012082F01AtanUp_exact q11EdgeS001G012082F01AtanH0_exact q11EdgeS001G012082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F01AtanDown = N3.frac (12976845361) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G012082F01AtanUp = N3.frac (25953690723) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G012082F01AtanH0 = N3.frac (8736166584525954796733988094050027412995026459311669666521343826507899135405817296569879211254426600163307797653767773477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3b8217568a4c28f2
  have hBridge7 : q11EdgeS001G012082F01AtanP6 = N3.frac (22804972484198137413075204127662019665498094607793076131900498600963712913816608927359510106908348623282732038224861817921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_61bbe25207b914c6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (12976845361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12976845361 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (12976845361 : Int) * (8736166584525954796733988094050027412995026459311669666521343826507899135405817296569879211254426600163307797653767773477 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (113367882815328850888093151349302329936247340224590895765161917642505019725146891037406398254897344817044222636398423015416306290197 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanH0) = N3.frac (113367882815328850888093151349302329936247340224590895765161917642505019725146891037406398254897344817044222636398423015416306290197) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12976845361 : Int) * (22804972484198137413075204127662019665498094607793076131900498600963712913816608927359510106908348623282732038224861817921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (295936601389299245293705503428178931672109720765478694450172809383502948054996854363756444710066217884217257841644372756754155514481 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanP6) = N3.frac (295936601389299245293705503428178931672109720765478694450172809383502948054996854363756444710066217884217257841644372756754155514481) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (295936601389299245293705503428178931672109720765478694450172809383502948054996854363756444710066217884217257841644372756754155514481 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (295936601389299245293705503428178931672109720765478694450172809383502948054996854363756444710066217884217257841644372756754155514481 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanP6) / (13 : Rat)) = N3.frac (295936601389299245293705503428178931672109720765478694450172809383502948054996854363756444710066217884217257841644372756754155514481) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((113367882815328850888093151349302329936247340224590895765161917642505019725146891037406398254897344817044222636398423015416306290197 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (295936601389299245293705503428178931672109720765478694450172809383502948054996854363756444710066217884217257841644372756754155514481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanH0) - ((q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanP6) / (13 : Rat))) = N3.frac (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((113367882815328850888093151349302329936247340224590895765161917642505019725146891037406398254897344817044222636398423015416306290197 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (295936601389299245293705503428178931672109720765478694450172809383502948054996854363756444710066217884217257841644372756754155514481 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (445423422114114161469389457507189774973790722423797832920219574849706527200847096480601466863318772875550655992847105321694517470257813125697491882566185849 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanH0) + ((q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanP6) / (13 : Rat))) = N3.frac (445423422114114161469389457507189774973790722423797832920219574849706527200847096480601466863318772875550655992847105321694517470257813125697491882566185849) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((25953690723 : Int) * 549755813888 - (12976845361 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G012082F01AtanUp - q11EdgeS001G012082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((445423422114114161469389457507189774973790722423797832920219574849706527200847096480601466863318772875550655992847105321694517470257813125697491882566185849 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanH0) + ((q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G012082F01AtanUp - q11EdgeS001G012082F01AtanDown)) = N3.frac (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082F01AtanSeries.lo = N3.frac (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e4ac1832d980887
  have hBridge52 : q11EdgeS001G012082F01AtanSeries.hi = N3.frac (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_531ffbfa8e55a52f
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanH0) - ((q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanP6) / (13 : Rat))) = q11EdgeS001G012082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanH0) + ((q11EdgeS001G012082F01AtanDown * q11EdgeS001G012082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G012082F01AtanUp - q11EdgeS001G012082F01AtanDown)) = q11EdgeS001G012082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_35b260d3ec1f3286 : q11EdgeS001G012082F01AtanShifted.lo = N3.frac (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee8f5b67fec7b546 : q11EdgeS001G012082F01AtanShifted.hi = N3.frac (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanShifted_exact : atanS q11EdgeS001G012082F01AtanReduced = q11EdgeS001G012082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082F01AtanReduced q11EdgeS001G012082F01AtanRatio q11EdgeS001G012082F01AtanIndex q11EdgeS001G012082F01AtanSeries q11EdgeS001G012082F01AtanShifted
    q11EdgeS001G012082F01AtanIndex_exact q11EdgeS001G012082F01AtanRatio_exact q11EdgeS001G012082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F01AtanSeries.lo = N3.frac (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0e4ac1832d980887
  have hBridge5 : q11EdgeS001G012082F01AtanSeries.hi = N3.frac (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_531ffbfa8e55a52f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082F01AtanSeries.lo) = N3.frac (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082F01AtanSeries.hi) = N3.frac (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082F01AtanShifted.lo = N3.frac (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35b260d3ec1f3286
  have hBridge17 : q11EdgeS001G012082F01AtanShifted.hi = N3.frac (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee8f5b67fec7b546
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082F01AtanSeries.lo) = q11EdgeS001G012082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082F01AtanSeries.hi) = q11EdgeS001G012082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_769543243568e71c : q11EdgeS001G012082F01AtanPositive.lo = N3.frac (556967429929698114083677374788942741788763186542030053150417772184758017432382593202667758667960167440855713619945920473745371796782973589249432677749724595921720452444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa419e4446608c76 : q11EdgeS001G012082F01AtanPositive.hi = N3.frac (556967429930025518588875372885991370933685396226496294624558499410116472315047581226730568763968453350752932172468006900386962622726792684053614902368284545973138708368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G012082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F01AtanPositive_exact : atanP q11EdgeS001G012082F01AtanMagnitude = q11EdgeS001G012082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082F01AtanMagnitude q11EdgeS001G012082F01AtanReduced q11EdgeS001G012082F01AtanShifted q11EdgeS001G012082F01AtanPositive
    q11EdgeS001G012082F01AtanReduced_exact q11EdgeS001G012082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F01AtanMagnitude = N3.frac (19542954877116227475221) (461306450850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt7 : (1 : Int) * 461306450850000000000 < (19542954877116227475221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19081648426266227475220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082F01AtanShifted.lo = N3.frac (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35b260d3ec1f3286
  have hBridge24 : q11EdgeS001G012082F01AtanShifted.hi = N3.frac (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee8f5b67fec7b546
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (445423422131279586695095496333188804174966647258080743483738083820708812997517612834988227405105783179810299039831285511192046929281916405052172157422367609 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556967429929698114083677374788942741788763186542030053150417772184758017432382593202667758667960167440855713619945920473745371796782973589249432677749724595921720452444971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082F01AtanShifted.hi) = N3.frac (556967429929698114083677374788942741788763186542030053150417772184758017432382593202667758667960167440855713619945920473745371796782973589249432677749724595921720452444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (445423422114114161467338616859561931203905343285040552923731854484801759848307398911573791433297644674809823831006346431756891873415217622493185584850832519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (556967429930025518588875372885991370933685396226496294624558499410116472315047581226730568763968453350752932172468006900386962622726792684053614902368284545973138708368597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082F01AtanShifted.lo) = N3.frac (556967429930025518588875372885991370933685396226496294624558499410116472315047581226730568763968453350752932172468006900386962622726792684053614902368284545973138708368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082F01AtanPositive.lo = N3.frac (556967429929698114083677374788942741788763186542030053150417772184758017432382593202667758667960167440855713619945920473745371796782973589249432677749724595921720452444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_769543243568e71c
  have hBridge46 : q11EdgeS001G012082F01AtanPositive.hi = N3.frac (556967429930025518588875372885991370933685396226496294624558499410116472315047581226730568763968453350752932172468006900386962622726792684053614902368284545973138708368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa419e4446608c76
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (556967429929698114083677374788942741788763186542030053150417772184758017432382593202667758667960167440855713619945920473745371796782973589249432677749724595921720452444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556967429929698114083677374788942741788763186542030053150417772184758017432382593202667758667960167440855713619945920473745371796782973589249432677749724595921720452444971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082F01AtanShifted.hi) = q11EdgeS001G012082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (556967429930025518588875372885991370933685396226496294624558499410116472315047581226730568763968453350752932172468006900386962622726792684053614902368284545973138708368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (556967429930025518588875372885991370933685396226496294624558499410116472315047581226730568763968453350752932172468006900386962622726792684053614902368284545973138708368597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082F01AtanShifted.lo) = q11EdgeS001G012082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082F01AtanValue_exact : atanI q11EdgeS001G012082F01AtanArgument = q11EdgeS001G012082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082F01AtanArgument q11EdgeS001G012082F01AtanMagnitude q11EdgeS001G012082F01AtanPositive q11EdgeS001G012082F01AtanValue
    q11EdgeS001G012082F01AtanMagnitude_exact q11EdgeS001G012082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F01AtanArgument = N3.frac (19542954877116227475221) (461306450850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt7 : (0 : Int) * 461306450850000000000 ≤ (19542954877116227475221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19542954877116227475221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082F01AtanPositive.lo = N3.frac (556967429929698114083677374788942741788763186542030053150417772184758017432382593202667758667960167440855713619945920473745371796782973589249432677749724595921720452444971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_769543243568e71c
  have hBridge10 : q11EdgeS001G012082F01AtanPositive.hi = N3.frac (556967429930025518588875372885991370933685396226496294624558499410116472315047581226730568763968453350752932172468006900386962622726792684053614902368284545973138708368597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aa419e4446608c76
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1701159954171 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (556967429929698114083677374788942741788763186542030053150417772184758017432382593202667758667960167440855713619945920473745371796782973589249432677749724595921720452444971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 216932408431197566724350993706788075678397785537195184383198621459555432340878650524269697160116013572761642393621323166178793485045533613671368562535505742201263275114496 rfl
  have hInt13 : (556967429929698114083677374788942741788763186542030053150417772184758017432382593202667758667960167440855713619945920473745371796782973589249432677749724595921720452444971 : Int) * 1099511627776 < ((1701159954171 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 143052649998201140635864167166256855502262959003844496872355235171036234795470385913027425175871175779928032134029905834334368920006730864080544340939694257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G012082F01AtanPositive.lo) = N3.frac (1701159954171) 1099511627776 := root129_rdn_cert (1701159954171 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1701159954173 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (556967429930025518588875372885991370933685396226496294624558499410116472315047581226730568763968453350752932172468006900386962622726792684053614902368284545973138708368597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 216932410453245600226624485396516919560005545949308305577919477952199832425375799613809855598824863758457765014420836141302455534210530898797167041136447210190240871350271 rfl
  have hInt17 : (556967429930025518588875372885991370933685396226496294624558499410116472315047581226730568763968453350752932172468006900386962622726792684053614902368284545973138708368597 : Int) * 1099511627776 ≤ (1701159954173 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 143052647976153107133590675476528011620655198591731375677634378678391834710973236823487266737162325594231909513230392859210706870841733578954745862338752789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G012082F01AtanPositive.hi) = N3.frac (1701159954173) 1099511627776 := root129_rup_cert (1701159954173 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082F01AtanValue.lo = N3.frac (1701159954171) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G012082F01AtanValue.hi = N3.frac (1701159954173) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701159954171 : Int) * 1099511627776 = (1701159954171 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082F01AtanPositive.lo) = q11EdgeS001G012082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701159954173 : Int) * 1099511627776 = (1701159954173 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082F01AtanPositive.hi) = q11EdgeS001G012082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082F01 : EV := ⟨⟨((1709171678979 : Rat) / 1099511627776), ((213646459873 : Rat) / 137438953472)⟩, ⟨((1497351867091 : Rat) / 1099511627776), ((374337966773 : Rat) / 274877906944)⟩, ⟨((1701159954171 : Rat) / 1099511627776), ((1701159954173 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G012082F01AtU_exact : edge q11EdgeS001G012082F01U q11EdgeS001G012082Y = q11EdgeS001G012082F01 := by
  refine q11Edge082_exact q11EdgeS001G012082F01U q11EdgeS001G012082Y q11EdgeS001G012082F01LogArgument q11EdgeS001G012082F01AtanArgument q11EdgeS001G012082F01LogValue q11EdgeS001G012082F01AtanValue q11EdgeS001G012082F01
    q11EdgeS001G012082F01LogArgument_exact q11EdgeS001G012082F01AtanArgument_exact q11EdgeS001G012082F01LogValue_exact q11EdgeS001G012082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F01U = N3.frac (19542954877116227475221) (5008115926149227645000) := rfl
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
  have hInt18 : (0 : Int) * 5008115926149227645000 ≤ (19542954877116227475221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19542954877116227475221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082F01LogValue.lo = N3.frac (1497351867091) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G012082F01LogValue.hi = N3.frac (374337966773) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1497351867091 : Int) * (1099511627776 : Int) = (1497351867091 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.lo) = N3.frac (1497351867091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (374337966773 : Int) * (274877906944 : Int) = (374337966773 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.hi) = N3.frac (374337966773) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082F01AtanValue.lo = N3.frac (1701159954171) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G012082F01AtanValue.hi = N3.frac (1701159954173) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1497351867091 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (397840239315 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.lo) - (1 : Rat)) = N3.frac (397840239315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1101296338810249418287825813504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19542954877116227475221 : Int) * (397840239315 : Int) * (1101296338810249418287825813504000 : Int) = (1554994769046833271162380174502723 : Int) * 5008115926149227645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.lo) - (1 : Rat))) = N3.frac (1554994769046833271162380174502723) (1101296338810249418287825813504000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (1701159954171 : Int) * (8603877646955073580373639168 : Int) = (1226181344979332287492734375 : Int) * 1001623185229845529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082F01AtanValue.lo) = N3.frac (1226181344979332287492734375) (8603877646955073580373639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1101296338810249418287825813504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (84715102985403801406755831808000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1554994769046833271162380174502723 : Int) * 8603877646955073580373639168 + (1226181344979332287492734375 : Int) * 1101296338810249418287825813504000) * (84715102985403801406755831808000 : Int) = (131688152400322138766265398038671 : Int) * 1101296338810249418287825813504000 * 8603877646955073580373639168 := rfl
  have hBridge57 : ((q11EdgeS001G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F01AtanValue.lo)) = N3.frac (131688152400322138766265398038671) (84715102985403801406755831808000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((374337966773 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (99460059829 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.hi) - (1 : Rat)) = N3.frac (99460059829) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (105893878731754751758444789760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19542954877116227475221 : Int) * (99460059829 : Int) * (105893878731754751758444789760000 : Int) = (149518727793340563667096482692093 : Int) * 5008115926149227645000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.hi) - (1 : Rat))) = N3.frac (149518727793340563667096482692093) (105893878731754751758444789760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (1701159954173 : Int) * (8603877646955073580373639168 : Int) = (1226181344980773870151640625 : Int) * 1001623185229845529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082F01AtanValue.hi) = N3.frac (1226181344980773870151640625) (8603877646955073580373639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (105893878731754751758444789760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8603877646955073580373639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1376620423512811772859782266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((149518727793340563667096482692093 : Int) * 8603877646955073580373639168 + (1226181344980773870151640625 : Int) * 105893878731754751758444789760000) * (1376620423512811772859782266880000 : Int) = (2139932476510351146896516774997209 : Int) * 105893878731754751758444789760000 * 8603877646955073580373639168 := rfl
  have hBridge77 : ((q11EdgeS001G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F01AtanValue.hi)) = N3.frac (2139932476510351146896516774997209) (1376620423512811772859782266880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (84715102985403801406755831808000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1709171678979 : Int) * 84715102985403801406755831808000 ≤ (131688152400322138766265398038671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50645800992273029144615841693696 rfl
  have hInt80 : (131688152400322138766265398038671 : Int) * 1099511627776 < ((1709171678979 : Int)+1) * 84715102985403801406755831808000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34069301993130772262139990114303 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F01AtanValue.lo))) = N3.frac (1709171678979) 1099511627776 := root129_rdn_cert (1709171678979 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1376620423512811772859782266880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1709171678984 : Int)-1) * 1376620423512811772859782266880000 < (2139932476510351146896516774997209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 942045007534761382571812463837183 rfl
  have hInt84 : (2139932476510351146896516774997209 : Int) * 1099511627776 ≤ (1709171678984 : Int) * 1376620423512811772859782266880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 434575415978050390287969803042816 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F01AtanValue.hi))) = N3.frac (1709171678984) 1099511627776 := root129_rup_cert (1709171678984 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082F01.g.lo = N3.frac (1709171678979) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1709171678979 : Int) * 1099511627776 = (1709171678979 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F01AtanValue.lo))) = q11EdgeS001G012082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082F01.g.hi = N3.frac (213646459873) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1709171678984 : Int) * 137438953472 = (213646459873 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F01AtanValue.hi))) = q11EdgeS001G012082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082F01.l.lo = N3.frac (1497351867091) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1497351867091 : Int) * 1099511627776 = (1497351867091 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.lo) = q11EdgeS001G012082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082F01.l.hi = N3.frac (374337966773) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (374337966773 : Int) * 274877906944 = (374337966773 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F01LogValue.hi) = q11EdgeS001G012082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082F01.a.lo = N3.frac (1701159954171) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1701159954171 : Int) * 1099511627776 = (1701159954171 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G012082F01AtanValue.lo = q11EdgeS001G012082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082F01.a.hi = N3.frac (1701159954173) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1701159954173 : Int) * 1099511627776 = (1701159954173 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G012082F01AtanValue.hi = q11EdgeS001G012082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082F01_exact : edge (q11EdgeS001G012082X + frequencyEdge 1) q11EdgeS001G012082Y = q11EdgeS001G012082F01 := by
  rw [q11EdgeS001G012082F01U_exact]
  exact q11EdgeS001G012082F01AtU_exact

end Li2Lean.P0.Q11Data
end
