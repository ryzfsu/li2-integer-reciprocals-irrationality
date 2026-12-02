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
def q11EdgeS001G012082F02U : Rat := ((24551070803265455120221 : Rat) / 5008115926149227645000)
def q11EdgeS001G012082F02LogArgument : Rat := ((602967881228549303177922262435777545563088841 : Rat) / 25081225129749536167070217430032246025000000)
def q11EdgeS001G012082F02AtanArgument : Rat := ((24551070803265455120221 : Rat) / 461306450850000000000)
theorem q11EdgeS001G012082F02U_exact : q11EdgeS001G012082X + frequencyEdge 2 = q11EdgeS001G012082F02U := by
  have hBridge1 : q11EdgeS001G012082X = N3.frac (12030780987892386007721) (5008115926149227645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030780987892386007721 : Int) * 2 + (5 : Int) * 5008115926149227645000) * (5008115926149227645000 : Int) = (24551070803265455120221 : Int) * 5008115926149227645000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G012082X + frequencyEdge 2) = N3.frac (24551070803265455120221) (5008115926149227645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G012082F02U = N3.frac (24551070803265455120221) (5008115926149227645000) := rfl
  have hInt9 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24551070803265455120221 : Int) * 5008115926149227645000 = (24551070803265455120221 : Int) * 5008115926149227645000 := rfl
  have hBridge12 : (q11EdgeS001G012082X + frequencyEdge 2) = q11EdgeS001G012082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G012082F02LogArgument_exact : q11EdgeS001G012082F02U ^ 2 + q11EdgeS001G012082Y ^ 2 = q11EdgeS001G012082F02LogArgument := by
  have hBridge1 : q11EdgeS001G012082F02U = N3.frac (24551070803265455120221) (5008115926149227645000) := rfl
  have hInt2 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24551070803265455120221 : Int) * (24551070803265455120221 : Int) * (25081225129749536167070217430032246025000000 : Int) = (602755077586953479712199762435777545563088841 : Int) * 5008115926149227645000 * 5008115926149227645000 := rfl
  have hBridge6 : (q11EdgeS001G012082F02U * q11EdgeS001G012082F02U) = N3.frac (602755077586953479712199762435777545563088841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02U ^ 2) = (q11EdgeS001G012082F02U * q11EdgeS001G012082F02U) := pow_two q11EdgeS001G012082F02U
  have hBridge8 : (q11EdgeS001G012082F02U ^ 2) = N3.frac (602755077586953479712199762435777545563088841) (25081225129749536167070217430032246025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((602755077586953479712199762435777545563088841 : Int) * 1003249005189981446682808697201289841 + (8512145663832938628900000000000000 : Int) * 25081225129749536167070217430032246025000000) * (25081225129749536167070217430032246025000000 : Int) = (602967881228549303177922262435777545563088841 : Int) * 25081225129749536167070217430032246025000000 * 1003249005189981446682808697201289841 := rfl
  have hBridge21 : ((q11EdgeS001G012082F02U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = N3.frac (602967881228549303177922262435777545563088841) (25081225129749536167070217430032246025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G012082F02LogArgument = N3.frac (602967881228549303177922262435777545563088841) (25081225129749536167070217430032246025000000) := rfl
  have hInt23 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (602967881228549303177922262435777545563088841 : Int) * 25081225129749536167070217430032246025000000 = (602967881228549303177922262435777545563088841 : Int) * 25081225129749536167070217430032246025000000 := rfl
  have hBridge26 : ((q11EdgeS001G012082F02U ^ 2) + (q11EdgeS001G012082Y ^ 2)) = q11EdgeS001G012082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G012082F02AtanArgument_exact : q11EdgeS001G012082F02U / q11EdgeS001G012082Y = q11EdgeS001G012082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G012082F02U = N3.frac (24551070803265455120221) (5008115926149227645000) := rfl
  have hBridge2 : q11EdgeS001G012082Y = N3.frac (92261290170000000) (1001623185229845529) := rfl
  have hInt3 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (92261290170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24551070803265455120221 : Int) * 1001623185229845529 * (461306450850000000000 : Int) = (24551070803265455120221 : Int) * 5008115926149227645000 * (92261290170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G012082F02U / q11EdgeS001G012082Y) = N3.frac (24551070803265455120221) (461306450850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G012082F02AtanArgument = N3.frac (24551070803265455120221) (461306450850000000000) := rfl
  have hInt10 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24551070803265455120221 : Int) * 461306450850000000000 = (24551070803265455120221 : Int) * 461306450850000000000 := rfl
  have hBridge13 : (q11EdgeS001G012082F02U / q11EdgeS001G012082Y) = q11EdgeS001G012082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G012082F02LogK : Int := 5
def q11EdgeS001G012082F02LogDown : Rat := ((826028973311 : Rat) / 1099511627776)
def q11EdgeS001G012082F02LogUp : Rat := ((3226675677 : Rat) / 4294967296)
def q11EdgeS001G012082F02LogY : Rat := ((-273482654465 : Rat) / 1925540601087)
theorem q11EdgeS001G012082F02LogK_exact : logRed q11EdgeS001G012082F02LogArgument = q11EdgeS001G012082F02LogK := by
  have hBridge1 : q11EdgeS001G012082F02LogArgument = N3.frac (602967881228549303177922262435777545563088841) (25081225129749536167070217430032246025000000) := rfl
  have hInt2 : (25081225129749536167070217430032246025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10788455556349437102050341458889357781312761 : Int) * 602967881228549303177922262435777545563088841 + (-259361022234297481483397990077575882674724282 : Int) * 25081225129749536167070217430032246025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G012082F02LogArgument.num = (602967881228549303177922262435777545563088841 : Int) ∧ q11EdgeS001G012082F02LogArgument.den = (25081225129749536167070217430032246025000000 : Nat) := N3.canonical hInt2 (10788455556349437102050341458889357781312761) (-259361022234297481483397990077575882674724282) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 602967881228549303177922262435777545563088841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (602967881228549303177922262435777545563088841 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 602967881228549303177922262435777545563088841 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (602967881228549303177922262435777545563088841 : Int) * 1 * (401299602075992578673123478880515936400000000 : Int) = (602967881228549303177922262435777545563088841 : Int) * 25081225129749536167070217430032246025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G012082F02LogArgument / pow2z (4 : Int)) = N3.frac (602967881228549303177922262435777545563088841) (401299602075992578673123478880515936400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (401299602075992578673123478880515936400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 401299602075992578673123478880515936399999999 rfl
  have hInt41 : (4 : Int) * 401299602075992578673123478880515936400000000 < (602967881228549303177922262435777545563088841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203705235381677594841272871785268891089266522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G012082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G012082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G012082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 602967881228549303177922262435777545563088841 : Int) - (Nat.log2 25081225129749536167070217430032246025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G012082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G012082F02LogDown_exact : rdn (q11EdgeS001G012082F02LogArgument / pow2z q11EdgeS001G012082F02LogK) = q11EdgeS001G012082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G012082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G012082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F02LogArgument = N3.frac (602967881228549303177922262435777545563088841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802599204151985157346246957761031872800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602967881228549303177922262435777545563088841 : Int) * 1 * (802599204151985157346246957761031872800000000 : Int) = (602967881228549303177922262435777545563088841 : Int) * 25081225129749536167070217430032246025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F02LogArgument / pow2z q11EdgeS001G012082F02LogK) = N3.frac (602967881228549303177922262435777545563088841) (802599204151985157346246957761031872800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802599204151985157346246957761031872800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (826028973311 : Int) * 802599204151985157346246957761031872800000000 ≤ (602967881228549303177922262435777545563088841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 358091094996672657948086609370271229611247616 rfl
  have hInt18 : (602967881228549303177922262435777545563088841 : Int) * 1099511627776 < ((826028973311 : Int)+1) * 802599204151985157346246957761031872800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 444508109155312499398160348390760643188752383 rfl
  have hBridge19 : (rdn (q11EdgeS001G012082F02LogArgument / pow2z q11EdgeS001G012082F02LogK)) = N3.frac (826028973311) 1099511627776 := root129_rdn_cert (826028973311 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082F02LogDown = N3.frac (826028973311) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826028973311 : Int) * 1099511627776 = (826028973311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G012082F02LogArgument / pow2z q11EdgeS001G012082F02LogK)) = q11EdgeS001G012082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082F02LogUp_exact : rup (q11EdgeS001G012082F02LogArgument / pow2z q11EdgeS001G012082F02LogK) = q11EdgeS001G012082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G012082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G012082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G012082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F02LogArgument = N3.frac (602967881228549303177922262435777545563088841) (25081225129749536167070217430032246025000000) := rfl
  have hInt10 : (25081225129749536167070217430032246025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (802599204151985157346246957761031872800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602967881228549303177922262435777545563088841 : Int) * 1 * (802599204151985157346246957761031872800000000 : Int) = (602967881228549303177922262435777545563088841 : Int) * 25081225129749536167070217430032246025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F02LogArgument / pow2z q11EdgeS001G012082F02LogK) = N3.frac (602967881228549303177922262435777545563088841) (802599204151985157346246957761031872800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (802599204151985157346246957761031872800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((826028973312 : Int)-1) * 802599204151985157346246957761031872800000000 < (602967881228549303177922262435777545563088841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 358091094996672657948086609370271229611247615 rfl
  have hInt18 : (602967881228549303177922262435777545563088841 : Int) * 1099511627776 ≤ (826028973312 : Int) * 802599204151985157346246957761031872800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 444508109155312499398160348390760643188752384 rfl
  have hBridge19 : (rup (q11EdgeS001G012082F02LogArgument / pow2z q11EdgeS001G012082F02LogK)) = N3.frac (826028973312) 1099511627776 := root129_rup_cert (826028973312 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G012082F02LogUp = N3.frac (3226675677) (4294967296) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (826028973312 : Int) * 4294967296 = (3226675677 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G012082F02LogArgument / pow2z q11EdgeS001G012082F02LogK)) = q11EdgeS001G012082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G012082F02LogY_exact : logCoordinate q11EdgeS001G012082F02LogDown = q11EdgeS001G012082F02LogY := by
  have hBridge1 : q11EdgeS001G012082F02LogDown = N3.frac (826028973311) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((826028973311 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-273482654465 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G012082F02LogDown - (1 : Rat)) = N3.frac (-273482654465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((826028973311 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1925540601087 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G012082F02LogDown + (1 : Rat)) = N3.frac (1925540601087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-273482654465 : Int) * 1099511627776 * (1925540601087 : Int) = (-273482654465 : Int) * 1099511627776 * (1925540601087 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G012082F02LogDown - (1 : Rat)) / (q11EdgeS001G012082F02LogDown + (1 : Rat))) = N3.frac (-273482654465) (1925540601087) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G012082F02LogDown = ((q11EdgeS001G012082F02LogDown - (1 : Rat)) / (q11EdgeS001G012082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G012082F02LogDown = N3.frac (-273482654465) (1925540601087) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt23 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-273482654465 : Int) * 1925540601087 = (-273482654465 : Int) * 1925540601087 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G012082F02LogDown = q11EdgeS001G012082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G012082F02LogH0 : Rat := ((18106827019095138682397820252859212108184647290520258913615851676463044236429351399718184460060550057175085328755509231921716 : Rat) / 17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791)
def q11EdgeS001G012082F02LogH1 : Rat := ((1636705489900424244624541008573431601000142966789793581541980584575102206628072362936879161984398533 : Rat) / 4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439)
def q11EdgeS001G012082F02LogH2 : Rat := ((1327385009402636705111963857166816530758829696818014379572988629487399373856 : Rat) / 6541171820871094458111964377106089010265450895861459803255071977563944186155)
def q11EdgeS001G012082F02LogH3 : Rat := ((51209888874911007208436884186215797721931840615357 : Rat) / 352841932504546793385042942188959273385828007545199)
def q11EdgeS001G012082F02LogH4 : Rat := ((1535478056719197821530492 : Rat) / 13594924223593112640465753)
def q11EdgeS001G012082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082F02LogP1 : Rat := ((74792762293222584436225 : Rat) / 3707706606434485265581569)
def q11EdgeS001G012082F02LogP2 : Rat := ((5593957291450498027506445230359099601092250625 : Rat) / 13747088279397927015001673072297114547499792501761)
def q11EdgeS001G012082F02LogP3 : Rat := ((418387517977896347977739170755619760148157144599013424124582028890625 : Rat) / 50970170032761774998275047094333161118951565422297089376013547877121643009)
def q11EdgeS001G012082F02LogP4 : Rat := ((31292358178572192132304544164506117406827530409566687113369132511496151026267511427812890625 : Rat) / 188982436161559857448812260024399307749239715280951707577476980146847019014343224979350519188101121)
def q11EdgeS001G012082F02LogP5 : Rat := ((2340441906844329604194706837240857714526063264969512527223746314693619954512442670356509766594026680169553212890625 : Rat) / 700691427056298850693286767239306657992281420768118644402778100198625939845516259845210762490512587793050928498186845838849)
def q11EdgeS001G012082F02LogP6 : Rat := ((175048115199704539783829793240365067246479512078867450125633271077499862919419098185944154734528886969777368154801087422504522168212890625 : Rat) / 2597958233168646483400991615349934479781572084443656186882870933218051110795855057172568361979042836929911688111105440336251647906062480807638574081)
theorem q11EdgeS001G012082F02LogH6_exact : hsum (q11EdgeS001G012082F02LogY ^ 2) 6 0 = q11EdgeS001G012082F02LogH6 := by
  have hBridge1 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt2 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge6 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge8 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G012082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G012082F02LogH5_exact : hsum (q11EdgeS001G012082F02LogY ^ 2) 5 1 = q11EdgeS001G012082F02LogH5 := by
  have hBridge1 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt2 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge6 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge8 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74792762293222584436225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3707706606434485265581569 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH6)) = q11EdgeS001G012082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F02LogY ^ 2) 5 0 q11EdgeS001G012082F02LogH6 q11EdgeS001G012082F02LogH5 q11EdgeS001G012082F02LogH6_exact hBridge32
theorem q11EdgeS001G012082F02LogH4_exact : hsum (q11EdgeS001G012082F02LogY ^ 2) 4 2 = q11EdgeS001G012082F02LogH4 := by
  have hBridge1 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt2 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge6 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge8 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F02LogH4 = N3.frac (1535478056719197821530492) (13594924223593112640465753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40784772670779337921397259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74792762293222584436225 : Int) * (1 : Int) * (40784772670779337921397259 : Int) = (74792762293222584436225 : Int) * 3707706606434485265581569 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH5) = N3.frac (74792762293222584436225) (40784772670779337921397259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40784772670779337921397259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13594924223593112640465753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40784772670779337921397259 + (74792762293222584436225 : Int) * 9) * (13594924223593112640465753 : Int) = (1535478056719197821530492 : Int) * 9 * 40784772670779337921397259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH5)) = N3.frac (1535478056719197821530492) (13594924223593112640465753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13594924223593112640465753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13594924223593112640465753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1535478056719197821530492 : Int) * 13594924223593112640465753 = (1535478056719197821530492 : Int) * 13594924223593112640465753 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH5)) = q11EdgeS001G012082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F02LogY ^ 2) 4 1 q11EdgeS001G012082F02LogH5 q11EdgeS001G012082F02LogH4 q11EdgeS001G012082F02LogH5_exact hBridge32
theorem q11EdgeS001G012082F02LogH3_exact : hsum (q11EdgeS001G012082F02LogY ^ 2) 3 3 = q11EdgeS001G012082F02LogH3 := by
  have hBridge1 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt2 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge6 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge8 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F02LogH3 = N3.frac (51209888874911007208436884186215797721931840615357) (352841932504546793385042942188959273385828007545199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F02LogH4 = N3.frac (1535478056719197821530492) (13594924223593112640465753) := rfl
  have hInt19 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13594924223593112640465753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50405990357792399055006134598422753340832572506457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74792762293222584436225 : Int) * (1535478056719197821530492 : Int) * (50405990357792399055006134598422753340832572506457 : Int) = (114842645302658307632964226827577768728466872700 : Int) * 3707706606434485265581569 * 13594924223593112640465753 := rfl
  have hBridge23 : ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH4) = N3.frac (114842645302658307632964226827577768728466872700) (50405990357792399055006134598422753340832572506457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50405990357792399055006134598422753340832572506457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352841932504546793385042942188959273385828007545199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50405990357792399055006134598422753340832572506457 + (114842645302658307632964226827577768728466872700 : Int) * 7) * (352841932504546793385042942188959273385828007545199 : Int) = (51209888874911007208436884186215797721931840615357 : Int) * 7 * 50405990357792399055006134598422753340832572506457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH4)) = N3.frac (51209888874911007208436884186215797721931840615357) (352841932504546793385042942188959273385828007545199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352841932504546793385042942188959273385828007545199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352841932504546793385042942188959273385828007545199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51209888874911007208436884186215797721931840615357 : Int) * 352841932504546793385042942188959273385828007545199 = (51209888874911007208436884186215797721931840615357 : Int) * 352841932504546793385042942188959273385828007545199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH4)) = q11EdgeS001G012082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F02LogY ^ 2) 3 2 q11EdgeS001G012082F02LogH4 q11EdgeS001G012082F02LogH3 q11EdgeS001G012082F02LogH4_exact hBridge32
theorem q11EdgeS001G012082F02LogH2_exact : hsum (q11EdgeS001G012082F02LogY ^ 2) 2 4 = q11EdgeS001G012082F02LogH2 := by
  have hBridge1 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt2 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge6 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge8 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F02LogH2 = N3.frac (1327385009402636705111963857166816530758829696818014379572988629487399373856) (6541171820871094458111964377106089010265450895861459803255071977563944186155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F02LogH3 = N3.frac (51209888874911007208436884186215797721931840615357) (352841932504546793385042942188959273385828007545199) := rfl
  have hInt19 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352841932504546793385042942188959273385828007545199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1308234364174218891622392875421217802053090179172291960651014395512788837231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74792762293222584436225 : Int) * (51209888874911007208436884186215797721931840615357 : Int) * (1308234364174218891622392875421217802053090179172291960651014395512788837231 : Int) = (3830129045683562697914196349119745741147903529144483784394846794922107325 : Int) * 3707706606434485265581569 * 352841932504546793385042942188959273385828007545199 := rfl
  have hBridge23 : ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH3) = N3.frac (3830129045683562697914196349119745741147903529144483784394846794922107325) (1308234364174218891622392875421217802053090179172291960651014395512788837231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1308234364174218891622392875421217802053090179172291960651014395512788837231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6541171820871094458111964377106089010265450895861459803255071977563944186155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1308234364174218891622392875421217802053090179172291960651014395512788837231 + (3830129045683562697914196349119745741147903529144483784394846794922107325 : Int) * 5) * (6541171820871094458111964377106089010265450895861459803255071977563944186155 : Int) = (1327385009402636705111963857166816530758829696818014379572988629487399373856 : Int) * 5 * 1308234364174218891622392875421217802053090179172291960651014395512788837231 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH3)) = N3.frac (1327385009402636705111963857166816530758829696818014379572988629487399373856) (6541171820871094458111964377106089010265450895861459803255071977563944186155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6541171820871094458111964377106089010265450895861459803255071977563944186155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6541171820871094458111964377106089010265450895861459803255071977563944186155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1327385009402636705111963857166816530758829696818014379572988629487399373856 : Int) * 6541171820871094458111964377106089010265450895861459803255071977563944186155 = (1327385009402636705111963857166816530758829696818014379572988629487399373856 : Int) * 6541171820871094458111964377106089010265450895861459803255071977563944186155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH3)) = q11EdgeS001G012082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F02LogY ^ 2) 2 3 q11EdgeS001G012082F02LogH3 q11EdgeS001G012082F02LogH2 q11EdgeS001G012082F02LogH3_exact hBridge32
theorem q11EdgeS001G012082F02LogH1_exact : hsum (q11EdgeS001G012082F02LogY ^ 2) 1 5 = q11EdgeS001G012082F02LogH1 := by
  have hBridge1 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt2 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge6 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge8 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F02LogH1 = N3.frac (1636705489900424244624541008573431601000142966789793581541980584575102206628072362936879161984398533) (4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F02LogH2 = N3.frac (1327385009402636705111963857166816530758829696818014379572988629487399373856) (6541171820871094458111964377106089010265450895861459803255071977563944186155) := rfl
  have hInt19 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6541171820871094458111964377106089010265450895861459803255071977563944186155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74792762293222584436225 : Int) * (1327385009402636705111963857166816530758829696818014379572988629487399373856 : Int) * (4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439 : Int) = (19855758295967686451369450586904190256647624941651194490233087763188821727580327002435831152866720 : Int) * 3707706606434485265581569 * 6541171820871094458111964377106089010265450895861459803255071977563944186155 := rfl
  have hBridge23 : ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH2) = N3.frac (19855758295967686451369450586904190256647624941651194490233087763188821727580327002435831152866720) (4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439 + (19855758295967686451369450586904190256647624941651194490233087763188821727580327002435831152866720 : Int) * 3) * (4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439 : Int) = (1636705489900424244624541008573431601000142966789793581541980584575102206628072362936879161984398533 : Int) * 3 * 4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH2)) = N3.frac (1636705489900424244624541008573431601000142966789793581541980584575102206628072362936879161984398533) (4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1636705489900424244624541008573431601000142966789793581541980584575102206628072362936879161984398533 : Int) * 4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439 = (1636705489900424244624541008573431601000142966789793581541980584575102206628072362936879161984398533 : Int) * 4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH2)) = q11EdgeS001G012082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F02LogY ^ 2) 1 4 q11EdgeS001G012082F02LogH2 q11EdgeS001G012082F02LogH1 q11EdgeS001G012082F02LogH2_exact hBridge32
theorem q11EdgeS001G012082F02LogH0_exact : hsum (q11EdgeS001G012082F02LogY ^ 2) 0 6 = q11EdgeS001G012082F02LogH0 := by
  have hBridge1 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt2 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge6 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge8 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G012082F02LogH0 = N3.frac (18106827019095138682397820252859212108184647290520258913615851676463044236429351399718184460060550057175085328755509231921716) (17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G012082F02LogH1 = N3.frac (1636705489900424244624541008573431601000142966789793581541980584575102206628072362936879161984398533) (4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439) := rfl
  have hInt19 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (74792762293222584436225 : Int) * (1636705489900424244624541008573431601000142966789793581541980584575102206628072362936879161984398533 : Int) * (17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791 : Int) = (122413724650134847936793227050341219716090824138547040611213771364978447061100730357774889470726970486778163968713522057925 : Int) * 3707706606434485265581569 * 4850549194813369674519514673959582232230486025544427161155242490435740154701476107803329992494595439 := rfl
  have hBridge23 : ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH1) = N3.frac (122413724650134847936793227050341219716090824138547040611213771364978447061100730357774889470726970486778163968713522057925) (17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791 + (122413724650134847936793227050341219716090824138547040611213771364978447061100730357774889470726970486778163968713522057925 : Int) * 1) * (17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791 : Int) = (18106827019095138682397820252859212108184647290520258913615851676463044236429351399718184460060550057175085328755509231921716 : Int) * 1 * 17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH1)) = N3.frac (18106827019095138682397820252859212108184647290520258913615851676463044236429351399718184460060550057175085328755509231921716) (17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18106827019095138682397820252859212108184647290520258913615851676463044236429351399718184460060550057175085328755509231921716 : Int) * 17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791 = (18106827019095138682397820252859212108184647290520258913615851676463044236429351399718184460060550057175085328755509231921716 : Int) * 17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G012082F02LogY ^ 2) * q11EdgeS001G012082F02LogH1)) = q11EdgeS001G012082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G012082F02LogY ^ 2) 0 5 q11EdgeS001G012082F02LogH1 q11EdgeS001G012082F02LogH0 q11EdgeS001G012082F02LogH1_exact hBridge32
theorem q11EdgeS001G012082F02LogP0_exact : (q11EdgeS001G012082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G012082F02LogP0 := by
  have hBridge1 : q11EdgeS001G012082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G012082F02LogP1_exact : (q11EdgeS001G012082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G012082F02LogP1 := by
  have hBridge1 : q11EdgeS001G012082F02LogP1 = N3.frac (74792762293222584436225) (3707706606434485265581569) := rfl
  have hBridge2 : q11EdgeS001G012082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt4 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge8 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge10 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (74792762293222584436225 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1 * 3707706606434485265581569 := rfl
  have hBridge15 : (q11EdgeS001G012082F02LogP0 * (q11EdgeS001G012082F02LogY ^ 2)) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74792762293222584436225 : Int) * 3707706606434485265581569 = (74792762293222584436225 : Int) * 3707706606434485265581569 := rfl
  have hBridge19 : (q11EdgeS001G012082F02LogP0 * (q11EdgeS001G012082F02LogY ^ 2)) = q11EdgeS001G012082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F02LogY ^ 2) 0 q11EdgeS001G012082F02LogP0 q11EdgeS001G012082F02LogP1 q11EdgeS001G012082F02LogP0_exact hBridge19
theorem q11EdgeS001G012082F02LogP2_exact : (q11EdgeS001G012082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G012082F02LogP2 := by
  have hBridge1 : q11EdgeS001G012082F02LogP2 = N3.frac (5593957291450498027506445230359099601092250625) (13747088279397927015001673072297114547499792501761) := rfl
  have hBridge2 : q11EdgeS001G012082F02LogP1 = N3.frac (74792762293222584436225) (3707706606434485265581569) := rfl
  have hBridge3 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt4 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge8 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge10 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge9.trans hBridge8
  have hInt11 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13747088279397927015001673072297114547499792501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74792762293222584436225 : Int) * (74792762293222584436225 : Int) * (13747088279397927015001673072297114547499792501761 : Int) = (5593957291450498027506445230359099601092250625 : Int) * 3707706606434485265581569 * 3707706606434485265581569 := rfl
  have hBridge15 : (q11EdgeS001G012082F02LogP1 * (q11EdgeS001G012082F02LogY ^ 2)) = N3.frac (5593957291450498027506445230359099601092250625) (13747088279397927015001673072297114547499792501761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13747088279397927015001673072297114547499792501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13747088279397927015001673072297114547499792501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5593957291450498027506445230359099601092250625 : Int) * 13747088279397927015001673072297114547499792501761 = (5593957291450498027506445230359099601092250625 : Int) * 13747088279397927015001673072297114547499792501761 := rfl
  have hBridge19 : (q11EdgeS001G012082F02LogP1 * (q11EdgeS001G012082F02LogY ^ 2)) = q11EdgeS001G012082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F02LogY ^ 2) 1 q11EdgeS001G012082F02LogP1 q11EdgeS001G012082F02LogP2 q11EdgeS001G012082F02LogP1_exact hBridge19
theorem q11EdgeS001G012082F02LogP3_exact : (q11EdgeS001G012082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G012082F02LogP3 := by
  have hBridge1 : q11EdgeS001G012082F02LogP3 = N3.frac (418387517977896347977739170755619760148157144599013424124582028890625) (50970170032761774998275047094333161118951565422297089376013547877121643009) := rfl
  have hBridge2 : q11EdgeS001G012082F02LogP2 = N3.frac (5593957291450498027506445230359099601092250625) (13747088279397927015001673072297114547499792501761) := rfl
  have hBridge3 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt4 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge8 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge10 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge9.trans hBridge8
  have hInt11 : (13747088279397927015001673072297114547499792501761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50970170032761774998275047094333161118951565422297089376013547877121643009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5593957291450498027506445230359099601092250625 : Int) * (74792762293222584436225 : Int) * (50970170032761774998275047094333161118951565422297089376013547877121643009 : Int) = (418387517977896347977739170755619760148157144599013424124582028890625 : Int) * 13747088279397927015001673072297114547499792501761 * 3707706606434485265581569 := rfl
  have hBridge15 : (q11EdgeS001G012082F02LogP2 * (q11EdgeS001G012082F02LogY ^ 2)) = N3.frac (418387517977896347977739170755619760148157144599013424124582028890625) (50970170032761774998275047094333161118951565422297089376013547877121643009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50970170032761774998275047094333161118951565422297089376013547877121643009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50970170032761774998275047094333161118951565422297089376013547877121643009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (418387517977896347977739170755619760148157144599013424124582028890625 : Int) * 50970170032761774998275047094333161118951565422297089376013547877121643009 = (418387517977896347977739170755619760148157144599013424124582028890625 : Int) * 50970170032761774998275047094333161118951565422297089376013547877121643009 := rfl
  have hBridge19 : (q11EdgeS001G012082F02LogP2 * (q11EdgeS001G012082F02LogY ^ 2)) = q11EdgeS001G012082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F02LogY ^ 2) 2 q11EdgeS001G012082F02LogP2 q11EdgeS001G012082F02LogP3 q11EdgeS001G012082F02LogP2_exact hBridge19
theorem q11EdgeS001G012082F02LogP4_exact : (q11EdgeS001G012082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G012082F02LogP4 := by
  have hBridge1 : q11EdgeS001G012082F02LogP4 = N3.frac (31292358178572192132304544164506117406827530409566687113369132511496151026267511427812890625) (188982436161559857448812260024399307749239715280951707577476980146847019014343224979350519188101121) := rfl
  have hBridge2 : q11EdgeS001G012082F02LogP3 = N3.frac (418387517977896347977739170755619760148157144599013424124582028890625) (50970170032761774998275047094333161118951565422297089376013547877121643009) := rfl
  have hBridge3 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt4 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge8 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge10 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge9.trans hBridge8
  have hInt11 : (50970170032761774998275047094333161118951565422297089376013547877121643009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188982436161559857448812260024399307749239715280951707577476980146847019014343224979350519188101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (418387517977896347977739170755619760148157144599013424124582028890625 : Int) * (74792762293222584436225 : Int) * (188982436161559857448812260024399307749239715280951707577476980146847019014343224979350519188101121 : Int) = (31292358178572192132304544164506117406827530409566687113369132511496151026267511427812890625 : Int) * 50970170032761774998275047094333161118951565422297089376013547877121643009 * 3707706606434485265581569 := rfl
  have hBridge15 : (q11EdgeS001G012082F02LogP3 * (q11EdgeS001G012082F02LogY ^ 2)) = N3.frac (31292358178572192132304544164506117406827530409566687113369132511496151026267511427812890625) (188982436161559857448812260024399307749239715280951707577476980146847019014343224979350519188101121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188982436161559857448812260024399307749239715280951707577476980146847019014343224979350519188101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188982436161559857448812260024399307749239715280951707577476980146847019014343224979350519188101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31292358178572192132304544164506117406827530409566687113369132511496151026267511427812890625 : Int) * 188982436161559857448812260024399307749239715280951707577476980146847019014343224979350519188101121 = (31292358178572192132304544164506117406827530409566687113369132511496151026267511427812890625 : Int) * 188982436161559857448812260024399307749239715280951707577476980146847019014343224979350519188101121 := rfl
  have hBridge19 : (q11EdgeS001G012082F02LogP3 * (q11EdgeS001G012082F02LogY ^ 2)) = q11EdgeS001G012082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F02LogY ^ 2) 3 q11EdgeS001G012082F02LogP3 q11EdgeS001G012082F02LogP4 q11EdgeS001G012082F02LogP3_exact hBridge19
theorem q11EdgeS001G012082F02LogP5_exact : (q11EdgeS001G012082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G012082F02LogP5 := by
  have hBridge1 : q11EdgeS001G012082F02LogP5 = N3.frac (2340441906844329604194706837240857714526063264969512527223746314693619954512442670356509766594026680169553212890625) (700691427056298850693286767239306657992281420768118644402778100198625939845516259845210762490512587793050928498186845838849) := rfl
  have hBridge2 : q11EdgeS001G012082F02LogP4 = N3.frac (31292358178572192132304544164506117406827530409566687113369132511496151026267511427812890625) (188982436161559857448812260024399307749239715280951707577476980146847019014343224979350519188101121) := rfl
  have hBridge3 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt4 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge8 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge10 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge9.trans hBridge8
  have hInt11 : (188982436161559857448812260024399307749239715280951707577476980146847019014343224979350519188101121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (700691427056298850693286767239306657992281420768118644402778100198625939845516259845210762490512587793050928498186845838849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31292358178572192132304544164506117406827530409566687113369132511496151026267511427812890625 : Int) * (74792762293222584436225 : Int) * (700691427056298850693286767239306657992281420768118644402778100198625939845516259845210762490512587793050928498186845838849 : Int) = (2340441906844329604194706837240857714526063264969512527223746314693619954512442670356509766594026680169553212890625 : Int) * 188982436161559857448812260024399307749239715280951707577476980146847019014343224979350519188101121 * 3707706606434485265581569 := rfl
  have hBridge15 : (q11EdgeS001G012082F02LogP4 * (q11EdgeS001G012082F02LogY ^ 2)) = N3.frac (2340441906844329604194706837240857714526063264969512527223746314693619954512442670356509766594026680169553212890625) (700691427056298850693286767239306657992281420768118644402778100198625939845516259845210762490512587793050928498186845838849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (700691427056298850693286767239306657992281420768118644402778100198625939845516259845210762490512587793050928498186845838849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (700691427056298850693286767239306657992281420768118644402778100198625939845516259845210762490512587793050928498186845838849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2340441906844329604194706837240857714526063264969512527223746314693619954512442670356509766594026680169553212890625 : Int) * 700691427056298850693286767239306657992281420768118644402778100198625939845516259845210762490512587793050928498186845838849 = (2340441906844329604194706837240857714526063264969512527223746314693619954512442670356509766594026680169553212890625 : Int) * 700691427056298850693286767239306657992281420768118644402778100198625939845516259845210762490512587793050928498186845838849 := rfl
  have hBridge19 : (q11EdgeS001G012082F02LogP4 * (q11EdgeS001G012082F02LogY ^ 2)) = q11EdgeS001G012082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F02LogY ^ 2) 4 q11EdgeS001G012082F02LogP4 q11EdgeS001G012082F02LogP5 q11EdgeS001G012082F02LogP4_exact hBridge19
theorem q11EdgeS001G012082F02LogP6_exact : (q11EdgeS001G012082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G012082F02LogP6 := by
  have hBridge1 : q11EdgeS001G012082F02LogP6 = N3.frac (175048115199704539783829793240365067246479512078867450125633271077499862919419098185944154734528886969777368154801087422504522168212890625) (2597958233168646483400991615349934479781572084443656186882870933218051110795855057172568361979042836929911688111105440336251647906062480807638574081) := rfl
  have hBridge2 : q11EdgeS001G012082F02LogP5 = N3.frac (2340441906844329604194706837240857714526063264969512527223746314693619954512442670356509766594026680169553212890625) (700691427056298850693286767239306657992281420768118644402778100198625939845516259845210762490512587793050928498186845838849) := rfl
  have hBridge3 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hInt4 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge8 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge10 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge9.trans hBridge8
  have hInt11 : (700691427056298850693286767239306657992281420768118644402778100198625939845516259845210762490512587793050928498186845838849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2597958233168646483400991615349934479781572084443656186882870933218051110795855057172568361979042836929911688111105440336251647906062480807638574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2340441906844329604194706837240857714526063264969512527223746314693619954512442670356509766594026680169553212890625 : Int) * (74792762293222584436225 : Int) * (2597958233168646483400991615349934479781572084443656186882870933218051110795855057172568361979042836929911688111105440336251647906062480807638574081 : Int) = (175048115199704539783829793240365067246479512078867450125633271077499862919419098185944154734528886969777368154801087422504522168212890625 : Int) * 700691427056298850693286767239306657992281420768118644402778100198625939845516259845210762490512587793050928498186845838849 * 3707706606434485265581569 := rfl
  have hBridge15 : (q11EdgeS001G012082F02LogP5 * (q11EdgeS001G012082F02LogY ^ 2)) = N3.frac (175048115199704539783829793240365067246479512078867450125633271077499862919419098185944154734528886969777368154801087422504522168212890625) (2597958233168646483400991615349934479781572084443656186882870933218051110795855057172568361979042836929911688111105440336251647906062480807638574081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2597958233168646483400991615349934479781572084443656186882870933218051110795855057172568361979042836929911688111105440336251647906062480807638574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2597958233168646483400991615349934479781572084443656186882870933218051110795855057172568361979042836929911688111105440336251647906062480807638574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175048115199704539783829793240365067246479512078867450125633271077499862919419098185944154734528886969777368154801087422504522168212890625 : Int) * 2597958233168646483400991615349934479781572084443656186882870933218051110795855057172568361979042836929911688111105440336251647906062480807638574081 = (175048115199704539783829793240365067246479512078867450125633271077499862919419098185944154734528886969777368154801087422504522168212890625 : Int) * 2597958233168646483400991615349934479781572084443656186882870933218051110795855057172568361979042836929911688111105440336251647906062480807638574081 := rfl
  have hBridge19 : (q11EdgeS001G012082F02LogP5 * (q11EdgeS001G012082F02LogY ^ 2)) = q11EdgeS001G012082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F02LogY ^ 2) 5 q11EdgeS001G012082F02LogP5 q11EdgeS001G012082F02LogP6 q11EdgeS001G012082F02LogP5_exact hBridge19
def q11EdgeS001G012082F02LogPositive : QI := ⟨((3496165904743 : Rat) / 1099511627776), ((3496165904789 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082F02LogPositive_exact : logPos q11EdgeS001G012082F02LogArgument q11EdgeS001G012082F02LogK = q11EdgeS001G012082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G012082F02LogArgument q11EdgeS001G012082F02LogK q11EdgeS001G012082F02LogDown q11EdgeS001G012082F02LogUp q11EdgeS001G012082F02LogY q11EdgeS001G012082F02LogH0 q11EdgeS001G012082F02LogP6 q11EdgeS001G012082F02LogPositive
    q11EdgeS001G012082F02LogDown_exact q11EdgeS001G012082F02LogUp_exact q11EdgeS001G012082F02LogY_exact q11EdgeS001G012082F02LogH0_exact q11EdgeS001G012082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F02LogDown = N3.frac (826028973311) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082F02LogUp = N3.frac (3226675677) (4294967296) := rfl
  have hBridge6 : q11EdgeS001G012082F02LogY = N3.frac (-273482654465) (1925540601087) := rfl
  have hBridge7 : q11EdgeS001G012082F02LogH0 = N3.frac (18106827019095138682397820252859212108184647290520258913615851676463044236429351399718184460060550057175085328755509231921716) (17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791) := rfl
  have hBridge8 : q11EdgeS001G012082F02LogP6 = N3.frac (175048115199704539783829793240365067246479512078867450125633271077499862919419098185944154734528886969777368154801087422504522168212890625) (2597958233168646483400991615349934479781572084443656186882870933218051110795855057172568361979042836929911688111105440336251647906062480807638574081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (826028973311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 826028973310 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G012082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1925540601087 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1925540601086 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-273482654465 : Int) * 1 < (0 : Int) * 1925540601087 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273482654464 rfl
  have hBridge16 : q11EdgeS001G012082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G012082F02LogY) = N3.frac (273482654465) (1925540601087) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-273482654465) (1925540601087))
  have hInt18 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-273482654465 : Int) * (18106827019095138682397820252859212108184647290520258913615851676463044236429351399718184460060550057175085328755509231921716 : Int) * (34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817 : Int) = (-4951903117120721769239458453881874833274806093371250438554740247780833700253418074233192339067872004264249854970933859738764204757861940 : Int) * 1925540601087 * 17984413294445003834461027025808870888468556466381711873004637905098065789368250669360409570589823086688307164786795709863791 := rfl
  have hBridge22 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogH0) = N3.frac (-4951903117120721769239458453881874833274806093371250438554740247780833700253418074233192339067872004264249854970933859738764204757861940) (34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4951903117120721769239458453881874833274806093371250438554740247780833700253418074233192339067872004264249854970933859738764204757861940 : Int) * (34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817 : Int) = (-9903806234241443538478916907763749666549612186742500877109480495561667400506836148466384678135744008528499709941867719477528409515723880 : Int) * 1 * 34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogH0)) = N3.frac (-9903806234241443538478916907763749666549612186742500877109480495561667400506836148466384678135744008528499709941867719477528409515723880) (34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2597958233168646483400991615349934479781572084443656186882870933218051110795855057172568361979042836929911688111105440336251647906062480807638574081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5002474057894476050290154163072759934044674959945457256074409701612926771120538781736196034412725141118943873615284841225101813505533834205718781156976318626047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273482654465 : Int) * (175048115199704539783829793240365067246479512078867450125633271077499862919419098185944154734528886969777368154801087422504522168212890625 : Int) * (5002474057894476050290154163072759934044674959945457256074409701612926771120538781736196034412725141118943873615284841225101813505533834205718781156976318626047 : Int) = (47872623203910311123792969139127152376225445389566700691244184713395573246876359367708473589049657399716664873056560422375061701029298573355712890625 : Int) * 1925540601087 * 2597958233168646483400991615349934479781572084443656186882870933218051110795855057172568361979042836929911688111105440336251647906062480807638574081 := rfl
  have hBridge32 : ((-q11EdgeS001G012082F02LogY) * q11EdgeS001G012082F02LogP6) = N3.frac (47872623203910311123792969139127152376225445389566700691244184713395573246876359367708473589049657399716664873056560422375061701029298573355712890625) (5002474057894476050290154163072759934044674959945457256074409701612926771120538781736196034412725141118943873615284841225101813505533834205718781156976318626047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1925540601087 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-273482654465 : Int) * (-273482654465 : Int) * (3707706606434485265581569 : Int) = (74792762293222584436225 : Int) * 1925540601087 * 1925540601087 := rfl
  have hBridge37 : (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) = N3.frac (74792762293222584436225) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G012082F02LogY ^ 2) = (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogY) := pow_two q11EdgeS001G012082F02LogY
  have hBridge39 : (q11EdgeS001G012082F02LogY ^ 2) = N3.frac (74792762293222584436225) (3707706606434485265581569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3707706606434485265581569 - (74792762293222584436225 : Int) * 1) * (3707706606434485265581569 : Int) = (3632913844141262681145344 : Int) * 1 * 3707706606434485265581569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G012082F02LogY ^ 2)) = N3.frac (3632913844141262681145344) (3707706606434485265581569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5002474057894476050290154163072759934044674959945457256074409701612926771120538781736196034412725141118943873615284841225101813505533834205718781156976318626047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3707706606434485265581569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4901562930665368175657863150026913200447938047061740991708802526006607781300646107991453272704027272455881126182823419265793323067940304283541955789834390863872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3632913844141262681145344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (47872623203910311123792969139127152376225445389566700691244184713395573246876359367708473589049657399716664873056560422375061701029298573355712890625 : Int) * 3707706606434485265581569 * (4901562930665368175657863150026913200447938047061740991708802526006607781300646107991453272704027272455881126182823419265793323067940304283541955789834390863872 : Int) = (47872623203910311123792969139127152376225445389566700691244184713395573246876359367708473589049657399716664873056560422375061701029298573355712890625 : Int) * 5002474057894476050290154163072759934044674959945457256074409701612926771120538781736196034412725141118943873615284841225101813505533834205718781156976318626047 * (3632913844141262681145344 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G012082F02LogY) * q11EdgeS001G012082F02LogP6) / ((1 : Rat) - (q11EdgeS001G012082F02LogY ^ 2))) = N3.frac (47872623203910311123792969139127152376225445389566700691244184713395573246876359367708473589049657399716664873056560422375061701029298573355712890625) (4901562930665368175657863150026913200447938047061740991708802526006607781300646107991453272704027272455881126182823419265793323067940304283541955789834390863872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4901562930665368175657863150026913200447938047061740991708802526006607781300646107991453272704027272455881126182823419265793323067940304283541955789834390863872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2450781465332684087828931575013456600223969023530870495854401263003303890650323053995726636352013636227940563091411709632896661533970152141770977894917195431936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (47872623203910311123792969139127152376225445389566700691244184713395573246876359367708473589049657399716664873056560422375061701029298573355712890625 : Int) * (2450781465332684087828931575013456600223969023530870495854401263003303890650323053995726636352013636227940563091411709632896661533970152141770977894917195431936 : Int) = (47872623203910311123792969139127152376225445389566700691244184713395573246876359367708473589049657399716664873056560422375061701029298573355712890625 : Int) * 1 * 4901562930665368175657863150026913200447938047061740991708802526006607781300646107991453272704027272455881126182823419265793323067940304283541955789834390863872 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G012082F02LogY) * q11EdgeS001G012082F02LogP6) / ((1 : Rat) - (q11EdgeS001G012082F02LogY ^ 2)))) = N3.frac (47872623203910311123792969139127152376225445389566700691244184713395573246876359367708473589049657399716664873056560422375061701029298573355712890625) (2450781465332684087828931575013456600223969023530870495854401263003303890650323053995726636352013636227940563091411709632896661533970152141770977894917195431936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G012082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G012082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G012082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G012082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((3226675677 : Int) * 1099511627776 - (826028973311 : Int) * 4294967296) * (1099511627776 : Int) = (1 : Int) * 4294967296 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G012082F02LogUp - q11EdgeS001G012082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (826028973311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (826028973311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (826028973311 : Int) = (1 : Int) * 1099511627776 * (826028973311 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G012082F02LogUp - q11EdgeS001G012082F02LogDown) / q11EdgeS001G012082F02LogDown) = N3.frac (1) (826028973311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2450781465332684087828931575013456600223969023530870495854401263003303890650323053995726636352013636227940563091411709632896661533970152141770977894917195431936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9903806234241443538478916907763749666549612186742500877109480495561667400506836148466384678135744008528499709941867719477528409515723880 : Int) * 2450781465332684087828931575013456600223969023530870495854401263003303890650323053995726636352013636227940563091411709632896661533970152141770977894917195431936 - (47872623203910311123792969139127152376225445389566700691244184713395573246876359367708473589049657399716664873056560422375061701029298573355712890625 : Int) * 34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817) * (188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072 : Int) = (-53969512170788619924217078554340824742185920509368779347263155293509603494672900737073449199785806942851897859824953171849802536336155286281746504294153370000205 : Int) * 34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817 * 2450781465332684087828931575013456600223969023530870495854401263003303890650323053995726636352013636227940563091411709632896661533970152141770977894917195431936 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082F02LogY) * q11EdgeS001G012082F02LogP6) / ((1 : Rat) - (q11EdgeS001G012082F02LogY ^ 2))))) = N3.frac (-53969512170788619924217078554340824742185920509368779347263155293509603494672900737073449199785806942851897859824953171849802536336155286281746504294153370000205) (188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G012082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17996804507314364887507222297290435620998918038547232454375161862492980916984069362418265437994484900431768737605924762891105932056017085544239549437391667200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-53969512170788619924217078554340824742185920509368779347263155293509603494672900737073449199785806942851897859824953171849802536336155286281746504294153370000205 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072) * (17996804507314364887507222297290435620998918038547232454375161862492980916984069362418265437994484900431768737605924762891105932056017085544239549437391667200000000000000000000 : Int) = (57225237754041775657540796151116051090769117366113948637087156313686888465451893482792170549001881529671068906847138456682400933812969545486086187811524235603983183818871121987 : Int) * 188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082F02LogY) * q11EdgeS001G012082F02LogP6) / ((1 : Rat) - (q11EdgeS001G012082F02LogY ^ 2))))) + ((q11EdgeS001G012082F02LogK : Rat) * L2.lo)) = N3.frac (57225237754041775657540796151116051090769117366113948637087156313686888465451893482792170549001881529671068906847138456682400933812969545486086187811524235603983183818871121987) (17996804507314364887507222297290435620998918038547232454375161862492980916984069362418265437994484900431768737605924762891105932056017085544239549437391667200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2450781465332684087828931575013456600223969023530870495854401263003303890650323053995726636352013636227940563091411709632896661533970152141770977894917195431936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9903806234241443538478916907763749666549612186742500877109480495561667400506836148466384678135744008528499709941867719477528409515723880 : Int) * 2450781465332684087828931575013456600223969023530870495854401263003303890650323053995726636352013636227940563091411709632896661533970152141770977894917195431936 + (47872623203910311123792969139127152376225445389566700691244184713395573246876359367708473589049657399716664873056560422375061701029298573355712890625 : Int) * 34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817) * (188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072 : Int) = (-53969512163416235950814890641276707494760339043430060757269883387057999048809982457054489857158702010138250620268586781399092231290395784323234523997373584843955 : Int) * 34629717985182666601472105823951365112958519955175842187929395080521314061741212527873933138394035503466792686298055371371796977036540817 * 2450781465332684087828931575013456600223969023530870495854401263003303890650323053995726636352013636227940563091411709632896661533970152141770977894917195431936 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F02LogY) * q11EdgeS001G012082F02LogP6) / ((1 : Rat) - (q11EdgeS001G012082F02LogY ^ 2))))) = N3.frac (-53969512163416235950814890641276707494760339043430060757269883387057999048809982457054489857158702010138250620268586781399092231290395784323234523997373584843955) (188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (826028973311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-53969512163416235950814890641276707494760339043430060757269883387057999048809982457054489857158702010138250620268586781399092231290395784323234523997373584843955 : Int) * 826028973311 + (1 : Int) * 188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072) * (188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072 : Int) = (-53969512163187781285267018540454598065046231272568422834947384374255827393906324477366364264650382218153160534715148927893051191733113476217316665479381975246003 : Int) * 188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072 * 826028973311 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F02LogY) * q11EdgeS001G012082F02LogP6) / ((1 : Rat) - (q11EdgeS001G012082F02LogY ^ 2))))) + ((q11EdgeS001G012082F02LogUp - q11EdgeS001G012082F02LogDown) / q11EdgeS001G012082F02LogDown)) = N3.frac (-53969512163187781285267018540454598065046231272568422834947384374255827393906324477366364264650382218153160534715148927893051191733113476217316665479381975246003) (188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G012082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17996804507314364887507222297290435620998918038547232454375161862492980916984069362418265437994484900431768737605924762891105932056017085544239549437391667200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-53969512163187781285267018540454598065046231272568422834947384374255827393906324477366364264650382218153160534715148927893051191733113476217316665479381975246003 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072) * (17996804507314364887507222297290435620998918038547232454375161862492980916984069362418265437994484900431768737605924762891105932056017085544239549437391667200000000000000000000 : Int) = (57225237754766648116942271187550158876084996033295014892981054227935656436650025115212076872724320256142692525936773303742080772126380811648299995251838519292412427525530736573 : Int) * 188710172830616674762827731276036158217245614811877028180788897251254399580074875157670950999105049989551423358038701641733042938115701714916365297908624048259072 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F02LogY) * q11EdgeS001G012082F02LogP6) / ((1 : Rat) - (q11EdgeS001G012082F02LogY ^ 2))))) + ((q11EdgeS001G012082F02LogUp - q11EdgeS001G012082F02LogDown) / q11EdgeS001G012082F02LogDown)) + ((q11EdgeS001G012082F02LogK : Rat) * L2.hi)) = N3.frac (57225237754766648116942271187550158876084996033295014892981054227935656436650025115212076872724320256142692525936773303742080772126380811648299995251838519292412427525530736573) (17996804507314364887507222297290435620998918038547232454375161862492980916984069362418265437994484900431768737605924762891105932056017085544239549437391667200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17996804507314364887507222297290435620998918038547232454375161862492980916984069362418265437994484900431768737605924762891105932056017085544239549437391667200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3496165904743 : Int) * 17996804507314364887507222297290435620998918038547232454375161862492980916984069362418265437994484900431768737605924762891105932056017085544239549437391667200000000000000000000 ≤ (57225237754041775657540796151116051090769117366113948637087156313686888465451893482792170549001881529671068906847138456682400933812969545486086187811524235603983183818871121987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17456198275974244287366243562455229345149506273285679914984819522927505309263138426550863413058795769597200064143992054081323258879206609378348590272527420418011282685833510912 rfl
  have hInt115 : (57225237754041775657540796151116051090769117366113948637087156313686888465451893482792170549001881529671068906847138456682400933812969545486086187811524235603983183818871121987 : Int) * 1099511627776 < ((3496165904743 : Int)+1) * 17996804507314364887507222297290435620998918038547232454375161862492980916984069362418265437994484900431768737605924762891105932056017085544239549437391667200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540606231340120600140978734835206275849411765261552539390342339565475607720930935867402024935689130834568673461932708809782673176810476165890959164864246781988717314166489087 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082F02LogY) * q11EdgeS001G012082F02LogP6) / ((1 : Rat) - (q11EdgeS001G012082F02LogY ^ 2))))) + ((q11EdgeS001G012082F02LogK : Rat) * L2.lo))) = N3.frac (3496165904743) 1099511627776 := root129_rdn_cert (3496165904743 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17996804507314364887507222297290435620998918038547232454375161862492980916984069362418265437994484900431768737605924762891105932056017085544239549437391667200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3496165904789 : Int)-1) * 17996804507314364887507222297290435620998918038547232454375161862492980916984069362418265437994484900431768737605924762891105932056017085544239549437391667200000000000000000000 < (57225237754766648116942271187550158876084996033295014892981054227935656436650025115212076872724320256142692525936773303742080772126380811648299995251838519292412427525530736573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4605693213336116354635997783281730092165702883865669109336671925334160216907313059223526462542281749020204811918764165368868025711329642330146888878185360927927967699485851647 rfl
  have hInt119 : (57225237754766648116942271187550158876084996033295014892981054227935656436650025115212076872724320256142692525936773303742080772126380811648299995251838519292412427525530736573 : Int) * 1099511627776 ≤ (3496165904789 : Int) * 17996804507314364887507222297290435620998918038547232454375161862492980916984069362418265437994484900431768737605924762891105932056017085544239549437391667200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13391111293978248532871224514008705528833215154681563345038489937158820700076756303194738975452203151411563925687160597522237906344687443214092660559206306272072032300514148352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F02LogY) * q11EdgeS001G012082F02LogP6) / ((1 : Rat) - (q11EdgeS001G012082F02LogY ^ 2))))) + ((q11EdgeS001G012082F02LogUp - q11EdgeS001G012082F02LogDown) / q11EdgeS001G012082F02LogDown)) + ((q11EdgeS001G012082F02LogK : Rat) * L2.hi))) = N3.frac (3496165904789) 1099511627776 := root129_rup_cert (3496165904789 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G012082F02LogPositive.lo = N3.frac (3496165904743) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G012082F02LogPositive.hi = N3.frac (3496165904789) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3496165904743 : Int) * 1099511627776 = (3496165904743 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G012082F02LogY) * q11EdgeS001G012082F02LogP6) / ((1 : Rat) - (q11EdgeS001G012082F02LogY ^ 2))))) + ((q11EdgeS001G012082F02LogK : Rat) * L2.lo))) = q11EdgeS001G012082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3496165904789 : Int) * 1099511627776 = (3496165904789 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G012082F02LogY * q11EdgeS001G012082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G012082F02LogY) * q11EdgeS001G012082F02LogP6) / ((1 : Rat) - (q11EdgeS001G012082F02LogY ^ 2))))) + ((q11EdgeS001G012082F02LogUp - q11EdgeS001G012082F02LogDown) / q11EdgeS001G012082F02LogDown)) + ((q11EdgeS001G012082F02LogK : Rat) * L2.hi))) = q11EdgeS001G012082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G012082F02LogValue : QI := ⟨((3496165904743 : Rat) / 1099511627776), ((3496165904789 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G012082F02LogValue_exact : logI q11EdgeS001G012082F02LogArgument = q11EdgeS001G012082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G012082F02LogArgument q11EdgeS001G012082F02LogK q11EdgeS001G012082F02LogPositive q11EdgeS001G012082F02LogValue q11EdgeS001G012082F02LogK_exact q11EdgeS001G012082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F02LogArgument = N3.frac (602967881228549303177922262435777545563088841) (25081225129749536167070217430032246025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25081225129749536167070217430032246025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081225129749536167070217430032246024999999 rfl
  have hInt7 : (0 : Int) * 25081225129749536167070217430032246025000000 < (602967881228549303177922262435777545563088841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602967881228549303177922262435777545563088840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G012082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082F02LogPositive.lo = N3.frac (3496165904743) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G012082F02LogPositive.hi = N3.frac (3496165904789) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G012082F02LogValue.lo = N3.frac (3496165904743) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G012082F02LogValue.hi = N3.frac (3496165904789) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3496165904743 : Int) * 1099511627776 = (3496165904743 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G012082F02LogPositive.lo = q11EdgeS001G012082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3496165904789 : Int) * 1099511627776 = (3496165904789 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G012082F02LogPositive.hi = q11EdgeS001G012082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G012082F02AtanMagnitude : Rat := ((24551070803265455120221 : Rat) / 461306450850000000000)
def q11EdgeS001G012082F02AtanReduced : Rat := ((461306450850000000000 : Rat) / 24551070803265455120221)
def q11EdgeS001G012082F02AtanRatio : Rat := ((461306450850000000000 : Rat) / 24551070803265455120221)
def q11EdgeS001G012082F02AtanDown : Rat := ((20659457615 : Rat) / 1099511627776)
def q11EdgeS001G012082F02AtanUp : Rat := ((1291216101 : Rat) / 68719476736)
def q11EdgeS001G012082F02AtanIndex : Nat := 0
theorem q11EdgeS001G012082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G012082F02AtanArgument = q11EdgeS001G012082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G012082F02AtanArgument = N3.frac (24551070803265455120221) (461306450850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt5 : (0 : Int) * 461306450850000000000 ≤ (24551070803265455120221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24551070803265455120221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G012082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G012082F02AtanMagnitude = N3.frac (24551070803265455120221) (461306450850000000000) := rfl
  have hInt8 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24551070803265455120221 : Int) * 461306450850000000000 = (24551070803265455120221 : Int) * 461306450850000000000 := rfl
  have hBridge11 : q11EdgeS001G012082F02AtanArgument = q11EdgeS001G012082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G012082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G012082F02AtanMagnitude = q11EdgeS001G012082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G012082F02AtanMagnitude = N3.frac (24551070803265455120221) (461306450850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt5 : (1 : Int) * 461306450850000000000 < (24551070803265455120221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24089764352415455120220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G012082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (461306450850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24551070803265455120221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24551070803265455120221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 461306450850000000000 * (24551070803265455120221 : Int) = (461306450850000000000 : Int) * 1 * (24551070803265455120221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G012082F02AtanMagnitude) = N3.frac (461306450850000000000) (24551070803265455120221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G012082F02AtanReduced = N3.frac (461306450850000000000) (24551070803265455120221) := rfl
  have hInt14 : (24551070803265455120221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24551070803265455120221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (461306450850000000000 : Int) * 24551070803265455120221 = (461306450850000000000 : Int) * 24551070803265455120221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G012082F02AtanMagnitude) = q11EdgeS001G012082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G012082F02AtanIndex_exact : atIdx q11EdgeS001G012082F02AtanReduced = q11EdgeS001G012082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G012082F02AtanReduced = N3.frac (461306450850000000000) (24551070803265455120221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24551070803265455120221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24551070803265455120220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (461306450850000000000 : Int) * 8 < (1 : Int) * 24551070803265455120221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20860619196465455120220 rfl
  have hBridge13 : q11EdgeS001G012082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G012082F02AtanIndex]
theorem q11EdgeS001G012082F02AtanRatio_exact : (q11EdgeS001G012082F02AtanReduced - (q11EdgeS001G012082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G012082F02AtanReduced * ((q11EdgeS001G012082F02AtanIndex : Rat) / 4)) = q11EdgeS001G012082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G012082F02AtanReduced = N3.frac (461306450850000000000) (24551070803265455120221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G012082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G012082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G012082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G012082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24551070803265455120221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24551070803265455120221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((461306450850000000000 : Int) * 1 - (0 : Int) * 24551070803265455120221) * (24551070803265455120221 : Int) = (461306450850000000000 : Int) * 24551070803265455120221 * 1 := rfl
  have hBridge16 : (q11EdgeS001G012082F02AtanReduced - ((q11EdgeS001G012082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (461306450850000000000) (24551070803265455120221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24551070803265455120221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (461306450850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24551070803265455120221 * 1 := rfl
  have hBridge22 : (q11EdgeS001G012082F02AtanReduced * ((q11EdgeS001G012082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G012082F02AtanReduced * ((q11EdgeS001G012082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24551070803265455120221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24551070803265455120221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (461306450850000000000 : Int) * 1 * (24551070803265455120221 : Int) = (461306450850000000000 : Int) * 24551070803265455120221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082F02AtanReduced - ((q11EdgeS001G012082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082F02AtanReduced * ((q11EdgeS001G012082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (461306450850000000000) (24551070803265455120221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G012082F02AtanRatio = N3.frac (461306450850000000000) (24551070803265455120221) := rfl
  have hInt35 : (24551070803265455120221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24551070803265455120221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (461306450850000000000 : Int) * 24551070803265455120221 = (461306450850000000000 : Int) * 24551070803265455120221 := rfl
  have hBridge38 : ((q11EdgeS001G012082F02AtanReduced - ((q11EdgeS001G012082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G012082F02AtanReduced * ((q11EdgeS001G012082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G012082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G012082F02AtanDown_exact : rdn q11EdgeS001G012082F02AtanRatio = q11EdgeS001G012082F02AtanDown := by
  have hBridge1 : q11EdgeS001G012082F02AtanRatio = N3.frac (461306450850000000000) (24551070803265455120221) := rfl
  have hInt2 : 0 < (24551070803265455120221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (20659457615 : Int) * 24551070803265455120221 ≤ (461306450850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14726165159709521067085 rfl
  have hInt4 : (461306450850000000000 : Int) * 1099511627776 < ((20659457615 : Int)+1) * 24551070803265455120221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9824905643555934053135 rfl
  have hBridge5 : (rdn q11EdgeS001G012082F02AtanRatio) = N3.frac (20659457615) 1099511627776 := root129_rdn_cert (20659457615 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20659457615 : Int) * 1099511627776 = (20659457615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G012082F02AtanRatio) = q11EdgeS001G012082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G012082F02AtanUp_exact : rup q11EdgeS001G012082F02AtanRatio = q11EdgeS001G012082F02AtanUp := by
  have hBridge1 : q11EdgeS001G012082F02AtanRatio = N3.frac (461306450850000000000) (24551070803265455120221) := rfl
  have hInt2 : 0 < (24551070803265455120221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((20659457616 : Int)-1) * 24551070803265455120221 < (461306450850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14726165159709521067084 rfl
  have hInt4 : (461306450850000000000 : Int) * 1099511627776 ≤ (20659457616 : Int) * 24551070803265455120221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9824905643555934053136 rfl
  have hBridge5 : (rup q11EdgeS001G012082F02AtanRatio) = N3.frac (20659457616) 1099511627776 := root129_rup_cert (20659457616 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G012082F02AtanUp = N3.frac (1291216101) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (20659457616 : Int) * 68719476736 = (1291216101 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G012082F02AtanRatio) = q11EdgeS001G012082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G012082F02AtanH0 : Rat := ((1789288614935300473468569071066673208975288825042709288320730942054379395255746600670623002475083353199218522744745445170593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G012082F02AtanH1 : Rat := ((493308511499223972247126797345087729492804047807016388029712469765801435958567541083804552212027071 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G012082F02AtanH2 : Rat := ((1224116325508884105171256292401846908545593929884455032847028924023968545893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G012082F02AtanH3 : Rat := ((144648942690149077393492263222471161029976015868799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G012082F02AtanH4 : Rat := ((13294342697060407088373911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G012082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G012082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G012082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G012082F02AtanP1 : Rat := ((426813188945981488225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G012082F02AtanP2 : Rat := ((182169498258238094451474398664385813650625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G012082F02AtanP3 : Rat := ((77752344480288021427408517349923317880219818745295757701390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G012082F02AtanP4 : Rat := ((33185726095658212128090266555014680907715216317421938774220717777703008589562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G012082F02AtanP5 : Rat := ((14164105582375757036568445239989168027874396954352411845798566407251843281281927661766223975670400390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G012082F02AtanP6 : Rat := ((6045427072181375152883059665697235466644114681552853689646952483115512613263910411705372981052325016502463116105058837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G012082F02AtanH6_exact : hsum (-q11EdgeS001G012082F02AtanDown ^ 2) 6 0 = q11EdgeS001G012082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20659457615 : Int) * (20659457615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02AtanDown ^ 2) = (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) := pow_two q11EdgeS001G012082F02AtanDown
  have hBridge8 : (q11EdgeS001G012082F02AtanDown ^ 2) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F02AtanDown ^ 2)) = N3.frac (-426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G012082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G012082F02AtanH5_exact : hsum (-q11EdgeS001G012082F02AtanDown ^ 2) 5 1 = q11EdgeS001G012082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20659457615 : Int) * (20659457615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02AtanDown ^ 2) = (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) := pow_two q11EdgeS001G012082F02AtanDown
  have hBridge8 : (q11EdgeS001G012082F02AtanDown ^ 2) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F02AtanDown ^ 2)) = N3.frac (-426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-426813188945981488225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH6)) = q11EdgeS001G012082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F02AtanDown ^ 2) 5 0 q11EdgeS001G012082F02AtanH6 q11EdgeS001G012082F02AtanH5 q11EdgeS001G012082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1eeb1ba9fa25b561 : q11EdgeS001G012082F02AtanH4 = N3.frac (13294342697060407088373911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanH4_exact : hsum (-q11EdgeS001G012082F02AtanDown ^ 2) 4 2 = q11EdgeS001G012082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20659457615 : Int) * (20659457615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02AtanDown ^ 2) = (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) := pow_two q11EdgeS001G012082F02AtanDown
  have hBridge8 : (q11EdgeS001G012082F02AtanDown ^ 2) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F02AtanDown ^ 2)) = N3.frac (-426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F02AtanH4 = N3.frac (13294342697060407088373911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1eeb1ba9fa25b561
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-426813188945981488225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-426813188945981488225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH5) = N3.frac (-426813188945981488225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-426813188945981488225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294342697060407088373911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH5)) = N3.frac (13294342697060407088373911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294342697060407088373911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294342697060407088373911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH5)) = q11EdgeS001G012082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F02AtanDown ^ 2) 4 1 q11EdgeS001G012082F02AtanH5 q11EdgeS001G012082F02AtanH4 q11EdgeS001G012082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3ca9180665a818a2 : q11EdgeS001G012082F02AtanH3 = N3.frac (144648942690149077393492263222471161029976015868799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanH3_exact : hsum (-q11EdgeS001G012082F02AtanDown ^ 2) 3 3 = q11EdgeS001G012082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20659457615 : Int) * (20659457615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02AtanDown ^ 2) = (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) := pow_two q11EdgeS001G012082F02AtanDown
  have hBridge8 : (q11EdgeS001G012082F02AtanDown ^ 2) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F02AtanDown ^ 2)) = N3.frac (-426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F02AtanH3 = N3.frac (144648942690149077393492263222471161029976015868799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ca9180665a818a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F02AtanH4 = N3.frac (13294342697060407088373911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1eeb1ba9fa25b561
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-426813188945981488225 : Int) * (13294342697060407088373911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-5674200801473072667505030920122559423043697975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH4) = N3.frac (-5674200801473072667505030920122559423043697975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-5674200801473072667505030920122559423043697975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144648942690149077393492263222471161029976015868799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH4)) = N3.frac (144648942690149077393492263222471161029976015868799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144648942690149077393492263222471161029976015868799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144648942690149077393492263222471161029976015868799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH4)) = q11EdgeS001G012082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F02AtanDown ^ 2) 3 2 q11EdgeS001G012082F02AtanH4 q11EdgeS001G012082F02AtanH3 q11EdgeS001G012082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_09083914825b877a : q11EdgeS001G012082F02AtanH2 = N3.frac (1224116325508884105171256292401846908545593929884455032847028924023968545893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanH2_exact : hsum (-q11EdgeS001G012082F02AtanDown ^ 2) 2 4 = q11EdgeS001G012082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20659457615 : Int) * (20659457615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02AtanDown ^ 2) = (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) := pow_two q11EdgeS001G012082F02AtanDown
  have hBridge8 : (q11EdgeS001G012082F02AtanDown ^ 2) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F02AtanDown ^ 2)) = N3.frac (-426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F02AtanH2 = N3.frac (1224116325508884105171256292401846908545593929884455032847028924023968545893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09083914825b877a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F02AtanH3 = N3.frac (144648942690149077393492263222471161029976015868799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3ca9180665a818a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-426813188945981488225 : Int) * (144648942690149077393492263222471161029976015868799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-61738076507247045993775122599124584570482130069781026248834694363391775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH3) = N3.frac (-61738076507247045993775122599124584570482130069781026248834694363391775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-61738076507247045993775122599124584570482130069781026248834694363391775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224116325508884105171256292401846908545593929884455032847028924023968545893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH3)) = N3.frac (1224116325508884105171256292401846908545593929884455032847028924023968545893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224116325508884105171256292401846908545593929884455032847028924023968545893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224116325508884105171256292401846908545593929884455032847028924023968545893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH3)) = q11EdgeS001G012082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F02AtanDown ^ 2) 2 3 q11EdgeS001G012082F02AtanH3 q11EdgeS001G012082F02AtanH2 q11EdgeS001G012082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3827584c09425f14 : q11EdgeS001G012082F02AtanH1 = N3.frac (493308511499223972247126797345087729492804047807016388029712469765801435958567541083804552212027071) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanH1_exact : hsum (-q11EdgeS001G012082F02AtanDown ^ 2) 1 5 = q11EdgeS001G012082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20659457615 : Int) * (20659457615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02AtanDown ^ 2) = (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) := pow_two q11EdgeS001G012082F02AtanDown
  have hBridge8 : (q11EdgeS001G012082F02AtanDown ^ 2) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F02AtanDown ^ 2)) = N3.frac (-426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F02AtanH1 = N3.frac (493308511499223972247126797345087729492804047807016388029712469765801435958567541083804552212027071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3827584c09425f14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F02AtanH2 = N3.frac (1224116325508884105171256292401846908545593929884455032847028924023968545893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09083914825b877a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-426813188945981488225 : Int) * (1224116325508884105171256292401846908545593929884455032847028924023968545893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-104493798506256786123216780078808980420696857370401828054141641131320696760425971499689870321985 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH2) = N3.frac (-104493798506256786123216780078808980420696857370401828054141641131320696760425971499689870321985) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-104493798506256786123216780078808980420696857370401828054141641131320696760425971499689870321985 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493308511499223972247126797345087729492804047807016388029712469765801435958567541083804552212027071 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH2)) = N3.frac (493308511499223972247126797345087729492804047807016388029712469765801435958567541083804552212027071) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493308511499223972247126797345087729492804047807016388029712469765801435958567541083804552212027071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493308511499223972247126797345087729492804047807016388029712469765801435958567541083804552212027071 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH2)) = q11EdgeS001G012082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F02AtanDown ^ 2) 1 4 q11EdgeS001G012082F02AtanH2 q11EdgeS001G012082F02AtanH1 q11EdgeS001G012082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ed0303c5faaf4876 : q11EdgeS001G012082F02AtanH0 = N3.frac (1789288614935300473468569071066673208975288825042709288320730942054379395255746600670623002475083353199218522744745445170593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanH0_exact : hsum (-q11EdgeS001G012082F02AtanDown ^ 2) 0 6 = q11EdgeS001G012082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20659457615 : Int) * (20659457615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G012082F02AtanDown ^ 2) = (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) := pow_two q11EdgeS001G012082F02AtanDown
  have hBridge8 : (q11EdgeS001G012082F02AtanDown ^ 2) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G012082F02AtanDown ^ 2)) = N3.frac (-426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G012082F02AtanH0 = N3.frac (1789288614935300473468569071066673208975288825042709288320730942054379395255746600670623002475083353199218522744745445170593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed0303c5faaf4876
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G012082F02AtanH1 = N3.frac (493308511499223972247126797345087729492804047807016388029712469765801435958567541083804552212027071) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3827584c09425f14
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-426813188945981488225 : Int) * (493308511499223972247126797345087729492804047807016388029712469765801435958567541083804552212027071 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-210550578927179162982915131414019935197289387942606070915992028289406801924347207721227348052163985862375432368567738975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH1) = N3.frac (-210550578927179162982915131414019935197289387942606070915992028289406801924347207721227348052163985862375432368567738975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-210550578927179162982915131414019935197289387942606070915992028289406801924347207721227348052163985862375432368567738975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789288614935300473468569071066673208975288825042709288320730942054379395255746600670623002475083353199218522744745445170593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH1)) = N3.frac (1789288614935300473468569071066673208975288825042709288320730942054379395255746600670623002475083353199218522744745445170593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789288614935300473468569071066673208975288825042709288320730942054379395255746600670623002475083353199218522744745445170593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789288614935300473468569071066673208975288825042709288320730942054379395255746600670623002475083353199218522744745445170593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G012082F02AtanDown ^ 2)) * q11EdgeS001G012082F02AtanH1)) = q11EdgeS001G012082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G012082F02AtanDown ^ 2) 0 5 q11EdgeS001G012082F02AtanH1 q11EdgeS001G012082F02AtanH0 q11EdgeS001G012082F02AtanH1_exact hBridge33
theorem q11EdgeS001G012082F02AtanP0_exact : (q11EdgeS001G012082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G012082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G012082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G012082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c23bea03554026e0 : q11EdgeS001G012082F02AtanP1 = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanP1_exact : (q11EdgeS001G012082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G012082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G012082F02AtanP1 = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c23bea03554026e0
  have hBridge2 : q11EdgeS001G012082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20659457615 : Int) * (20659457615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F02AtanDown ^ 2) = (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) := pow_two q11EdgeS001G012082F02AtanDown
  have hBridge10 : (q11EdgeS001G012082F02AtanDown ^ 2) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (426813188945981488225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F02AtanP0 * (q11EdgeS001G012082F02AtanDown ^ 2)) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (426813188945981488225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (426813188945981488225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F02AtanP0 * (q11EdgeS001G012082F02AtanDown ^ 2)) = q11EdgeS001G012082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F02AtanDown ^ 2) 0 q11EdgeS001G012082F02AtanP0 q11EdgeS001G012082F02AtanP1 q11EdgeS001G012082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a4b0c9962e578bb : q11EdgeS001G012082F02AtanP2 = N3.frac (182169498258238094451474398664385813650625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanP2_exact : (q11EdgeS001G012082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G012082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G012082F02AtanP2 = N3.frac (182169498258238094451474398664385813650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a4b0c9962e578bb
  have hBridge2 : q11EdgeS001G012082F02AtanP1 = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c23bea03554026e0
  have hBridge3 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20659457615 : Int) * (20659457615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F02AtanDown ^ 2) = (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) := pow_two q11EdgeS001G012082F02AtanDown
  have hBridge10 : (q11EdgeS001G012082F02AtanDown ^ 2) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (426813188945981488225 : Int) * (426813188945981488225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (182169498258238094451474398664385813650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F02AtanP1 * (q11EdgeS001G012082F02AtanDown ^ 2)) = N3.frac (182169498258238094451474398664385813650625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182169498258238094451474398664385813650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (182169498258238094451474398664385813650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F02AtanP1 * (q11EdgeS001G012082F02AtanDown ^ 2)) = q11EdgeS001G012082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F02AtanDown ^ 2) 1 q11EdgeS001G012082F02AtanP1 q11EdgeS001G012082F02AtanP2 q11EdgeS001G012082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6bbbd65eb64603fa : q11EdgeS001G012082F02AtanP3 = N3.frac (77752344480288021427408517349923317880219818745295757701390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanP3_exact : (q11EdgeS001G012082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G012082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G012082F02AtanP3 = N3.frac (77752344480288021427408517349923317880219818745295757701390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6bbbd65eb64603fa
  have hBridge2 : q11EdgeS001G012082F02AtanP2 = N3.frac (182169498258238094451474398664385813650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7a4b0c9962e578bb
  have hBridge3 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20659457615 : Int) * (20659457615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F02AtanDown ^ 2) = (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) := pow_two q11EdgeS001G012082F02AtanDown
  have hBridge10 : (q11EdgeS001G012082F02AtanDown ^ 2) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182169498258238094451474398664385813650625 : Int) * (426813188945981488225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (77752344480288021427408517349923317880219818745295757701390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F02AtanP2 * (q11EdgeS001G012082F02AtanDown ^ 2)) = N3.frac (77752344480288021427408517349923317880219818745295757701390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77752344480288021427408517349923317880219818745295757701390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (77752344480288021427408517349923317880219818745295757701390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F02AtanP2 * (q11EdgeS001G012082F02AtanDown ^ 2)) = q11EdgeS001G012082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F02AtanDown ^ 2) 2 q11EdgeS001G012082F02AtanP2 q11EdgeS001G012082F02AtanP3 q11EdgeS001G012082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_67f8a7939c0d927c : q11EdgeS001G012082F02AtanP4 = N3.frac (33185726095658212128090266555014680907715216317421938774220717777703008589562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanP4_exact : (q11EdgeS001G012082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G012082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G012082F02AtanP4 = N3.frac (33185726095658212128090266555014680907715216317421938774220717777703008589562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_67f8a7939c0d927c
  have hBridge2 : q11EdgeS001G012082F02AtanP3 = N3.frac (77752344480288021427408517349923317880219818745295757701390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6bbbd65eb64603fa
  have hBridge3 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20659457615 : Int) * (20659457615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F02AtanDown ^ 2) = (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) := pow_two q11EdgeS001G012082F02AtanDown
  have hBridge10 : (q11EdgeS001G012082F02AtanDown ^ 2) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77752344480288021427408517349923317880219818745295757701390625 : Int) * (426813188945981488225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (33185726095658212128090266555014680907715216317421938774220717777703008589562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F02AtanP3 * (q11EdgeS001G012082F02AtanDown ^ 2)) = N3.frac (33185726095658212128090266555014680907715216317421938774220717777703008589562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33185726095658212128090266555014680907715216317421938774220717777703008589562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (33185726095658212128090266555014680907715216317421938774220717777703008589562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F02AtanP3 * (q11EdgeS001G012082F02AtanDown ^ 2)) = q11EdgeS001G012082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F02AtanDown ^ 2) 3 q11EdgeS001G012082F02AtanP3 q11EdgeS001G012082F02AtanP4 q11EdgeS001G012082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_221db792296c2c2e : q11EdgeS001G012082F02AtanP5 = N3.frac (14164105582375757036568445239989168027874396954352411845798566407251843281281927661766223975670400390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanP5_exact : (q11EdgeS001G012082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G012082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G012082F02AtanP5 = N3.frac (14164105582375757036568445239989168027874396954352411845798566407251843281281927661766223975670400390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_221db792296c2c2e
  have hBridge2 : q11EdgeS001G012082F02AtanP4 = N3.frac (33185726095658212128090266555014680907715216317421938774220717777703008589562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_67f8a7939c0d927c
  have hBridge3 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20659457615 : Int) * (20659457615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F02AtanDown ^ 2) = (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) := pow_two q11EdgeS001G012082F02AtanDown
  have hBridge10 : (q11EdgeS001G012082F02AtanDown ^ 2) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33185726095658212128090266555014680907715216317421938774220717777703008589562890625 : Int) * (426813188945981488225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (14164105582375757036568445239989168027874396954352411845798566407251843281281927661766223975670400390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F02AtanP4 * (q11EdgeS001G012082F02AtanDown ^ 2)) = N3.frac (14164105582375757036568445239989168027874396954352411845798566407251843281281927661766223975670400390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14164105582375757036568445239989168027874396954352411845798566407251843281281927661766223975670400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (14164105582375757036568445239989168027874396954352411845798566407251843281281927661766223975670400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F02AtanP4 * (q11EdgeS001G012082F02AtanDown ^ 2)) = q11EdgeS001G012082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F02AtanDown ^ 2) 4 q11EdgeS001G012082F02AtanP4 q11EdgeS001G012082F02AtanP5 q11EdgeS001G012082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_36655e53e0116857 : q11EdgeS001G012082F02AtanP6 = N3.frac (6045427072181375152883059665697235466644114681552853689646952483115512613263910411705372981052325016502463116105058837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanP6_exact : (q11EdgeS001G012082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G012082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G012082F02AtanP6 = N3.frac (6045427072181375152883059665697235466644114681552853689646952483115512613263910411705372981052325016502463116105058837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_36655e53e0116857
  have hBridge2 : q11EdgeS001G012082F02AtanP5 = N3.frac (14164105582375757036568445239989168027874396954352411845798566407251843281281927661766223975670400390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_221db792296c2c2e
  have hBridge3 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20659457615 : Int) * (20659457615 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (426813188945981488225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G012082F02AtanDown ^ 2) = (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanDown) := pow_two q11EdgeS001G012082F02AtanDown
  have hBridge10 : (q11EdgeS001G012082F02AtanDown ^ 2) = N3.frac (426813188945981488225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14164105582375757036568445239989168027874396954352411845798566407251843281281927661766223975670400390625 : Int) * (426813188945981488225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6045427072181375152883059665697235466644114681552853689646952483115512613263910411705372981052325016502463116105058837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G012082F02AtanP5 * (q11EdgeS001G012082F02AtanDown ^ 2)) = N3.frac (6045427072181375152883059665697235466644114681552853689646952483115512613263910411705372981052325016502463116105058837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6045427072181375152883059665697235466644114681552853689646952483115512613263910411705372981052325016502463116105058837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6045427072181375152883059665697235466644114681552853689646952483115512613263910411705372981052325016502463116105058837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G012082F02AtanP5 * (q11EdgeS001G012082F02AtanDown ^ 2)) = q11EdgeS001G012082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G012082F02AtanDown ^ 2) 5 q11EdgeS001G012082F02AtanP5 q11EdgeS001G012082F02AtanP6 q11EdgeS001G012082F02AtanP5_exact hBridge19
def q11EdgeS001G012082F02AtanSeries : QI := ⟨((580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285 : Rat) / (9009 * 2 ^ 520)), ((580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G012082F02AtanShifted : QI := ⟨((580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285 : Rat) / (9009 * 2 ^ 520)), ((580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G012082F02AtanPositive : QI := ⟨((4576870431674659057520726501831234951830761186586705484957748211935008808604631466081397971227917273592691612010501096304227115536902312198798234341080447318818920744524905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4576870431677341155227004566952074511482646922172344844710165401789523106026197875007333726243768256362367592558233702905230756766609461438695617545940560691583765500859843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G012082F02AtanValue : QI := ⟨((426612949833 : Rat) / 274877906944), ((853225899667 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_cba1e30eef34ac02 : q11EdgeS001G012082F02AtanSeries.lo = N3.frac (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0d9f7e2ef12f7f4 : q11EdgeS001G012082F02AtanSeries.hi = N3.frac (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanSeries_exact : atser q11EdgeS001G012082F02AtanRatio = q11EdgeS001G012082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G012082F02AtanRatio q11EdgeS001G012082F02AtanDown q11EdgeS001G012082F02AtanUp q11EdgeS001G012082F02AtanH0 q11EdgeS001G012082F02AtanP6 q11EdgeS001G012082F02AtanSeries
    q11EdgeS001G012082F02AtanDown_exact q11EdgeS001G012082F02AtanUp_exact q11EdgeS001G012082F02AtanH0_exact q11EdgeS001G012082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F02AtanDown = N3.frac (20659457615) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G012082F02AtanUp = N3.frac (1291216101) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G012082F02AtanH0 = N3.frac (1789288614935300473468569071066673208975288825042709288320730942054379395255746600670623002475083353199218522744745445170593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ed0303c5faaf4876
  have hBridge7 : q11EdgeS001G012082F02AtanP6 = N3.frac (6045427072181375152883059665697235466644114681552853689646952483115512613263910411705372981052325016502463116105058837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_36655e53e0116857
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (20659457615 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20659457615 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G012082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (20659457615 : Int) * (1789288614935300473468569071066673208975288825042709288320730942054379395255746600670623002475083353199218522744745445170593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (36965732301257896098913334758401857999881017063353003106828955423191472141415428981735066495278024629011329721767981988466172527915695 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanH0) = N3.frac (36965732301257896098913334758401857999881017063353003106828955423191472141415428981735066495278024629011329721767981988466172527915695) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20659457615 : Int) * (6045427072181375152883059665697235466644114681552853689646952483115512613263910411705372981052325016502463116105058837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (124895244362304665563401716214988105545808833552740403183557579138843935982723643959784352969816706775636812290273286948482523193359375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanP6) = N3.frac (124895244362304665563401716214988105545808833552740403183557579138843935982723643959784352969816706775636812290273286948482523193359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (124895244362304665563401716214988105545808833552740403183557579138843935982723643959784352969816706775636812290273286948482523193359375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (124895244362304665563401716214988105545808833552740403183557579138843935982723643959784352969816706775636812290273286948482523193359375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanP6) / (13 : Rat)) = N3.frac (124895244362304665563401716214988105545808833552740403183557579138843935982723643959784352969816706775636812290273286948482523193359375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((36965732301257896098913334758401857999881017063353003106828955423191472141415428981735066495278024629011329721767981988466172527915695 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (124895244362304665563401716214988105545808833552740403183557579138843935982723643959784352969816706775636812290273286948482523193359375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanH0) - ((q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanP6) / (13 : Rat))) = N3.frac (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((36965732301257896098913334758401857999881017063353003106828955423191472141415428981735066495278024629011329721767981988466172527915695 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (124895244362304665563401716214988105545808833552740403183557579138843935982723643959784352969816706775636812290273286948482523193359375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (580954766859391266008341206010769086794344829491065618109651866068404300169390024398736321176204490515186282271638756243115748381914203372633207725844207867035 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanH0) + ((q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanP6) / (13 : Rat))) = N3.frac (580954766859391266008341206010769086794344829491065618109651866068404300169390024398736321176204490515186282271638756243115748381914203372633207725844207867035) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1291216101 : Int) * 1099511627776 - (20659457615 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G012082F02AtanUp - q11EdgeS001G012082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((580954766859391266008341206010769086794344829491065618109651866068404300169390024398736321176204490515186282271638756243115748381914203372633207725844207867035 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanH0) + ((q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G012082F02AtanUp - q11EdgeS001G012082F02AtanDown)) = N3.frac (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G012082F02AtanSeries.lo = N3.frac (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cba1e30eef34ac02
  have hBridge52 : q11EdgeS001G012082F02AtanSeries.hi = N3.frac (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0d9f7e2ef12f7f4
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanH0) - ((q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanP6) / (13 : Rat))) = q11EdgeS001G012082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanH0) + ((q11EdgeS001G012082F02AtanDown * q11EdgeS001G012082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G012082F02AtanUp - q11EdgeS001G012082F02AtanDown)) = q11EdgeS001G012082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_dad00d5f9f03d68b : q11EdgeS001G012082F02AtanShifted.lo = N3.frac (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acf36d96eb9b96fa : q11EdgeS001G012082F02AtanShifted.hi = N3.frac (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanShifted_exact : atanS q11EdgeS001G012082F02AtanReduced = q11EdgeS001G012082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G012082F02AtanReduced q11EdgeS001G012082F02AtanRatio q11EdgeS001G012082F02AtanIndex q11EdgeS001G012082F02AtanSeries q11EdgeS001G012082F02AtanShifted
    q11EdgeS001G012082F02AtanIndex_exact q11EdgeS001G012082F02AtanRatio_exact q11EdgeS001G012082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F02AtanSeries.lo = N3.frac (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cba1e30eef34ac02
  have hBridge5 : q11EdgeS001G012082F02AtanSeries.hi = N3.frac (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0d9f7e2ef12f7f4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G012082F02AtanSeries.lo) = N3.frac (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G012082F02AtanSeries.hi) = N3.frac (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G012082F02AtanShifted.lo = N3.frac (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dad00d5f9f03d68b
  have hBridge17 : q11EdgeS001G012082F02AtanShifted.hi = N3.frac (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acf36d96eb9b96fa
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G012082F02AtanSeries.lo) = q11EdgeS001G012082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G012082F02AtanSeries.hi) = q11EdgeS001G012082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G012082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_54128d1f7f45f99e : q11EdgeS001G012082F02AtanPositive.lo = N3.frac (4576870431674659057520726501831234951830761186586705484957748211935008808604631466081397971227917273592691612010501096304227115536902312198798234341080447318818920744524905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dad3daf1319d7697 : q11EdgeS001G012082F02AtanPositive.hi = N3.frac (4576870431677341155227004566952074511482646922172344844710165401789523106026197875007333726243768256362367592558233702905230756766609461438695617545940560691583765500859843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G012082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G012082F02AtanPositive_exact : atanP q11EdgeS001G012082F02AtanMagnitude = q11EdgeS001G012082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G012082F02AtanMagnitude q11EdgeS001G012082F02AtanReduced q11EdgeS001G012082F02AtanShifted q11EdgeS001G012082F02AtanPositive
    q11EdgeS001G012082F02AtanReduced_exact q11EdgeS001G012082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F02AtanMagnitude = N3.frac (24551070803265455120221) (461306450850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt7 : (1 : Int) * 461306450850000000000 < (24551070803265455120221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24089764352415455120220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G012082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G012082F02AtanShifted.lo = N3.frac (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dad00d5f9f03d68b
  have hBridge24 : q11EdgeS001G012082F02AtanShifted.hi = N3.frac (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acf36d96eb9b96fa
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (580954766887515098698137980023285896237551464739554738776920591166494445218654998393763589647868328197685281439817637065588500647579294185527915888168576062619 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4576870431674659057520726501831234951830761186586705484957748211935008808604631466081397971227917273592691612010501096304227115536902312198798234341080447318818920744524905557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082F02AtanShifted.hi) = N3.frac (4576870431674659057520726501831234951830761186586705484957748211935008808604631466081397971227917273592691612010501096304227115536902312198798234341080447318818920744524905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (580954766859391266008168101202082932527873954712391644595365375025100201970577613594049883480932435544658021158422590287524715760079884596922610948698211773285 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4576870431677341155227004566952074511482646922172344844710165401789523106026197875007333726243768256362367592558233702905230756766609461438695617545940560691583765500859843499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082F02AtanShifted.lo) = N3.frac (4576870431677341155227004566952074511482646922172344844710165401789523106026197875007333726243768256362367592558233702905230756766609461438695617545940560691583765500859843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G012082F02AtanPositive.lo = N3.frac (4576870431674659057520726501831234951830761186586705484957748211935008808604631466081397971227917273592691612010501096304227115536902312198798234341080447318818920744524905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54128d1f7f45f99e
  have hBridge46 : q11EdgeS001G012082F02AtanPositive.hi = N3.frac (4576870431677341155227004566952074511482646922172344844710165401789523106026197875007333726243768256362367592558233702905230756766609461438695617545940560691583765500859843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dad3daf1319d7697
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4576870431674659057520726501831234951830761186586705484957748211935008808604631466081397971227917273592691612010501096304227115536902312198798234341080447318818920744524905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4576870431674659057520726501831234951830761186586705484957748211935008808604631466081397971227917273592691612010501096304227115536902312198798234341080447318818920744524905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G012082F02AtanShifted.hi) = q11EdgeS001G012082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4576870431677341155227004566952074511482646922172344844710165401789523106026197875007333726243768256362367592558233702905230756766609461438695617545940560691583765500859843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4576870431677341155227004566952074511482646922172344844710165401789523106026197875007333726243768256362367592558233702905230756766609461438695617545940560691583765500859843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G012082F02AtanShifted.lo) = q11EdgeS001G012082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G012082F02AtanValue_exact : atanI q11EdgeS001G012082F02AtanArgument = q11EdgeS001G012082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G012082F02AtanArgument q11EdgeS001G012082F02AtanMagnitude q11EdgeS001G012082F02AtanPositive q11EdgeS001G012082F02AtanValue
    q11EdgeS001G012082F02AtanMagnitude_exact q11EdgeS001G012082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F02AtanArgument = N3.frac (24551070803265455120221) (461306450850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (461306450850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 461306450849999999999 rfl
  have hInt7 : (0 : Int) * 461306450850000000000 ≤ (24551070803265455120221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24551070803265455120221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G012082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G012082F02AtanPositive.lo = N3.frac (4576870431674659057520726501831234951830761186586705484957748211935008808604631466081397971227917273592691612010501096304227115536902312198798234341080447318818920744524905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54128d1f7f45f99e
  have hBridge10 : q11EdgeS001G012082F02AtanPositive.hi = N3.frac (4576870431677341155227004566952074511482646922172344844710165401789523106026197875007333726243768256362367592558233702905230756766609461438695617545940560691583765500859843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dad3daf1319d7697
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1706451799332 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4576870431674659057520726501831234951830761186586705484957748211935008808604631466081397971227917273592691612010501096304227115536902312198798234341080447318818920744524905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2206890503202003703421565648843311444260655920050253303597111134716400805021233619512199628118246335931042789750327753978307999403903280997918544011270436800112748749737951232 rfl
  have hInt13 : (4576870431674659057520726501831234951830761186586705484957748211935008808604631466081397971227917273592691612010501096304227115536902312198798234341080447318818920744524905557 : Int) * 1099511627776 < ((1706451799332 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 742107095451630507273316949028672631971316899229943765248386058801406132159737686982138398058160719246191023980191113993895827018284869603825126493998401599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G012082F02AtanPositive.lo) = N3.frac (1706451799332) 1099511627776 := root129_rdn_cert (1706451799332 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1706451799334 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4576870431677341155227004566952074511482646922172344844710165401789523106026197875007333726243768256362367592558233702905230756766609461438695617545940560691583765500859843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2206890519432440808224717423551264409750144191844741002332261721050075833678740134495732348877605544880199325880765009784518161525848061174761802370581522105878453218101428223 rfl
  have hInt17 : (4576870431677341155227004566952074511482646922172344844710165401789523106026197875007333726243768256362367592558233702905230756766609461438695617545940560691583765500859843499 : Int) * 1099511627776 ≤ (1706451799334 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 742107079221193402470165174320719666481828627435456066513235472467731103502231171998605677298801510297034487849753858187685664896340089426981868134687316294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G012082F02AtanPositive.hi) = N3.frac (1706451799334) 1099511627776 := root129_rup_cert (1706451799334 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G012082F02AtanValue.lo = N3.frac (426612949833) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G012082F02AtanValue.hi = N3.frac (853225899667) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1706451799332 : Int) * 274877906944 = (426612949833 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G012082F02AtanPositive.lo) = q11EdgeS001G012082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1706451799334 : Int) * 549755813888 = (853225899667 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G012082F02AtanPositive.hi) = q11EdgeS001G012082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G012082F02 : EV := ⟨⟨((3336647549821 : Rat) / 1099511627776), ((3336647549935 : Rat) / 1099511627776)⟩, ⟨((3496165904743 : Rat) / 2199023255552), ((3496165904789 : Rat) / 2199023255552)⟩, ⟨((426612949833 : Rat) / 274877906944), ((853225899667 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G012082F02AtU_exact : edge q11EdgeS001G012082F02U q11EdgeS001G012082Y = q11EdgeS001G012082F02 := by
  refine q11Edge082_exact q11EdgeS001G012082F02U q11EdgeS001G012082Y q11EdgeS001G012082F02LogArgument q11EdgeS001G012082F02AtanArgument q11EdgeS001G012082F02LogValue q11EdgeS001G012082F02AtanValue q11EdgeS001G012082F02
    q11EdgeS001G012082F02LogArgument_exact q11EdgeS001G012082F02AtanArgument_exact q11EdgeS001G012082F02LogValue_exact q11EdgeS001G012082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G012082F02U = N3.frac (24551070803265455120221) (5008115926149227645000) := rfl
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
  have hInt18 : (0 : Int) * 5008115926149227645000 ≤ (24551070803265455120221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24551070803265455120221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G012082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1001623185229845529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001623185229845528 rfl
  have hInt22 : (0 : Int) * 1001623185229845529 ≤ (92261290170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92261290170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G012082F02LogValue.lo = N3.frac (3496165904743) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G012082F02LogValue.hi = N3.frac (3496165904789) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3496165904743 : Int) * (2199023255552 : Int) = (3496165904743 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.lo) = N3.frac (3496165904743) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3496165904789 : Int) * (2199023255552 : Int) = (3496165904789 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.hi) = N3.frac (3496165904789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G012082F02AtanValue.lo = N3.frac (426612949833) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G012082F02AtanValue.hi = N3.frac (853225899667) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3496165904743 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297142649191 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.lo) - (1 : Rat)) = N3.frac (1297142649191) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24551070803265455120221 : Int) * (1297142649191 : Int) * (11012963388102494182878258135040000 : Int) = (31846241022223564828257783333391211 : Int) * 5008115926149227645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.lo) - (1 : Rat))) = N3.frac (31846241022223564828257783333391211) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (92261290170000000 : Int) * (426612949833 : Int) * (2150969411738768395093409792 : Int) = (307498915272047390950078125 : Int) * 1001623185229845529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G012082Y * q11EdgeS001G012082F02AtanValue.lo) = N3.frac (307498915272047390950078125) (2150969411738768395093409792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150969411738768395093409792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31846241022223564828257783333391211 : Int) * 2150969411738768395093409792 + (307498915272047390950078125 : Int) * 11012963388102494182878258135040000) * (11012963388102494182878258135040000 : Int) = (33420635468416447469922183333391211 : Int) * 11012963388102494182878258135040000 * 2150969411738768395093409792 := rfl
  have hBridge57 : ((q11EdgeS001G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F02AtanValue.lo)) = N3.frac (33420635468416447469922183333391211) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3496165904789 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1297142649237 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.hi) - (1 : Rat)) = N3.frac (1297142649237) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5008115926149227645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24551070803265455120221 : Int) * (1297142649237 : Int) * (11012963388102494182878258135040000 : Int) = (31846241023352914085207994268921377 : Int) * 5008115926149227645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.hi) - (1 : Rat))) = N3.frac (31846241023352914085207994268921377) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1001623185229845529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (92261290170000000 : Int) * (853225899667 : Int) * (4301938823477536790186819584 : Int) = (614997830544815573229609375 : Int) * 1001623185229845529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G012082Y * q11EdgeS001G012082F02AtanValue.hi) = N3.frac (614997830544815573229609375) (4301938823477536790186819584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4301938823477536790186819584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11012963388102494182878258135040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31846241023352914085207994268921377 : Int) * 4301938823477536790186819584 + (614997830544815573229609375 : Int) * 11012963388102494182878258135040000) * (11012963388102494182878258135040000 : Int) = (33420635469547641952675794268921377 : Int) * 11012963388102494182878258135040000 * 4301938823477536790186819584 := rfl
  have hBridge77 : ((q11EdgeS001G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F02AtanValue.hi)) = N3.frac (33420635469547641952675794268921377) (11012963388102494182878258135040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11012963388102494182878258135040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3336647549821 : Int) * 11012963388102494182878258135040000 ≤ (33420635468416447469922183333391211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6322476985691101135291154994036736 rfl
  have hInt80 : (33420635468416447469922183333391211 : Int) * 1099511627776 < ((3336647549821 : Int)+1) * 11012963388102494182878258135040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4690486402411393047587103141003263 rfl
  have hBridge81 : (rdn ((q11EdgeS001G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F02AtanValue.lo))) = N3.frac (3336647549821) 1099511627776 := root129_rdn_cert (3336647549821 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11012963388102494182878258135040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3336647549935 : Int)-1) * 11012963388102494182878258135040000 < (33420635469547641952675794268921377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5619101193762376936614997946007551 rfl
  have hInt84 : (33420635469547641952675794268921377 : Int) * 1099511627776 ≤ (3336647549935 : Int) * 11012963388102494182878258135040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5393862194340117246263260189032448 rfl
  have hBridge85 : (rup ((q11EdgeS001G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F02AtanValue.hi))) = N3.frac (3336647549935) 1099511627776 := root129_rup_cert (3336647549935 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G012082F02.g.lo = N3.frac (3336647549821) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3336647549821 : Int) * 1099511627776 = (3336647549821 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F02AtanValue.lo))) = q11EdgeS001G012082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G012082F02.g.hi = N3.frac (3336647549935) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3336647549935 : Int) * 1099511627776 = (3336647549935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G012082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G012082Y * q11EdgeS001G012082F02AtanValue.hi))) = q11EdgeS001G012082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G012082F02.l.lo = N3.frac (3496165904743) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3496165904743 : Int) * 2199023255552 = (3496165904743 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.lo) = q11EdgeS001G012082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G012082F02.l.hi = N3.frac (3496165904789) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3496165904789 : Int) * 2199023255552 = (3496165904789 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G012082F02LogValue.hi) = q11EdgeS001G012082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G012082F02.a.lo = N3.frac (426612949833) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (426612949833 : Int) * 274877906944 = (426612949833 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G012082F02AtanValue.lo = q11EdgeS001G012082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G012082F02.a.hi = N3.frac (853225899667) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (853225899667 : Int) * 549755813888 = (853225899667 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G012082F02AtanValue.hi = q11EdgeS001G012082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G012082F02_exact : edge (q11EdgeS001G012082X + frequencyEdge 2) q11EdgeS001G012082Y = q11EdgeS001G012082F02 := by
  rw [q11EdgeS001G012082F02U_exact]
  exact q11EdgeS001G012082F02AtU_exact

end Li2Lean.P0.Q11Data
end
