/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G012.Coordinates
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
def q11EdgeS003G012082F03U : Rat := ((29743795000377680614221 : Rat) / 5063226162868732645000)
def q11EdgeS003G012082F03LogArgument : Rat := ((886351162627991913848092160036358351827436841 : Rat) / 25636259176358429956649613388488696025000000)
def q11EdgeS003G012082F03AtanArgument : Rat := ((29743795000377680614221 : Rat) / 1287564213350000000000)
theorem q11EdgeS003G012082F03U_exact : q11EdgeS003G012082X + frequencyEdge 3 = q11EdgeS003G012082F03U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 2 + (7 : Int) * 5063226162868732645000) * (5063226162868732645000 : Int) = (29743795000377680614221 : Int) * 5063226162868732645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G012082X + frequencyEdge 3) = N3.frac (29743795000377680614221) (5063226162868732645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082F03U = N3.frac (29743795000377680614221) (5063226162868732645000) := rfl
  have hInt9 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29743795000377680614221 : Int) * 5063226162868732645000 = (29743795000377680614221 : Int) * 5063226162868732645000 := rfl
  have hBridge12 : (q11EdgeS003G012082X + frequencyEdge 3) = q11EdgeS003G012082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082F03LogArgument_exact : q11EdgeS003G012082F03U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082F03LogArgument := by
  have hBridge1 : q11EdgeS003G012082F03U = N3.frac (29743795000377680614221) (5063226162868732645000) := rfl
  have hInt2 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29743795000377680614221 : Int) * (29743795000377680614221 : Int) * (25636259176358429956649613388488696025000000 : Int) = (884693341024492309529869660036358351827436841 : Int) * 5063226162868732645000 * 5063226162868732645000 := rfl
  have hBridge6 : (q11EdgeS003G012082F03U * q11EdgeS003G012082F03U) = N3.frac (884693341024492309529869660036358351827436841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03U ^ 2) = (q11EdgeS003G012082F03U * q11EdgeS003G012082F03U) := pow_two q11EdgeS003G012082F03U
  have hBridge8 : (q11EdgeS003G012082F03U ^ 2) = N3.frac (884693341024492309529869660036358351827436841) (25636259176358429956649613388488696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt10 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257512842670000000 : Int) * (257512842670000000 : Int) * (1025450367054337198265984535539547841 : Int) = (66312864139984172728900000000000000 : Int) * 1012645232573746529 * 1012645232573746529 := rfl
  have hBridge14 : (q11EdgeS003G012082Y * q11EdgeS003G012082Y) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G012082Y ^ 2) = (q11EdgeS003G012082Y * q11EdgeS003G012082Y) := pow_two q11EdgeS003G012082Y
  have hBridge16 : (q11EdgeS003G012082Y ^ 2) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := hBridge15.trans hBridge14
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((884693341024492309529869660036358351827436841 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 25636259176358429956649613388488696025000000) * (25636259176358429956649613388488696025000000 : Int) = (886351162627991913848092160036358351827436841 : Int) * 25636259176358429956649613388488696025000000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082F03U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (886351162627991913848092160036358351827436841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082F03LogArgument = N3.frac (886351162627991913848092160036358351827436841) (25636259176358429956649613388488696025000000) := rfl
  have hInt23 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (886351162627991913848092160036358351827436841 : Int) * 25636259176358429956649613388488696025000000 = (886351162627991913848092160036358351827436841 : Int) * 25636259176358429956649613388488696025000000 := rfl
  have hBridge26 : ((q11EdgeS003G012082F03U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082F03AtanArgument_exact : q11EdgeS003G012082F03U / q11EdgeS003G012082Y = q11EdgeS003G012082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G012082F03U = N3.frac (29743795000377680614221) (5063226162868732645000) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29743795000377680614221 : Int) * 1012645232573746529 * (1287564213350000000000 : Int) = (29743795000377680614221 : Int) * 5063226162868732645000 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082F03U / q11EdgeS003G012082Y) = N3.frac (29743795000377680614221) (1287564213350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082F03AtanArgument = N3.frac (29743795000377680614221) (1287564213350000000000) := rfl
  have hInt10 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29743795000377680614221 : Int) * 1287564213350000000000 = (29743795000377680614221 : Int) * 1287564213350000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082F03U / q11EdgeS003G012082Y) = q11EdgeS003G012082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082F03LogK : Int := 5
def q11EdgeS003G012082F03LogDown : Rat := ((1187957799949 : Rat) / 1099511627776)
def q11EdgeS003G012082F03LogUp : Rat := ((593978899975 : Rat) / 549755813888)
def q11EdgeS003G012082F03LogY : Rat := ((88446172173 : Rat) / 2287469427725)
theorem q11EdgeS003G012082F03LogK_exact : logRed q11EdgeS003G012082F03LogArgument = q11EdgeS003G012082F03LogK := by
  have hBridge1 : q11EdgeS003G012082F03LogArgument = N3.frac (886351162627991913848092160036358351827436841) (25636259176358429956649613388488696025000000) := rfl
  have hInt2 : (25636259176358429956649613388488696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11560449320208228214869563412214344655204761 : Int) * 886351162627991913848092160036358351827436841 + (-399692389789766889342464725116721791248185466 : Int) * 25636259176358429956649613388488696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082F03LogArgument.num = (886351162627991913848092160036358351827436841 : Int) ∧ q11EdgeS003G012082F03LogArgument.den = (25636259176358429956649613388488696025000000 : Nat) := N3.canonical hInt2 (11560449320208228214869563412214344655204761) (-399692389789766889342464725116721791248185466) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 886351162627991913848092160036358351827436841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (886351162627991913848092160036358351827436841 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 886351162627991913848092160036358351827436841 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25636259176358429956649613388488696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25636259176358429956649613388488696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25636259176358429956649613388488696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (820360293643469758612787628431638272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (886351162627991913848092160036358351827436841 : Int) * 1 * (820360293643469758612787628431638272800000000 : Int) = (886351162627991913848092160036358351827436841 : Int) * 25636259176358429956649613388488696025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082F03LogArgument / pow2z (5 : Int)) = N3.frac (886351162627991913848092160036358351827436841) (820360293643469758612787628431638272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (820360293643469758612787628431638272800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820360293643469758612787628431638272799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (886351162627991913848092160036358351827436841 : Int) * 3 ≤ (4 : Int) * 820360293643469758612787628431638272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 622387686689903292906874033617478035717689477 rfl
  have hBridge42 : (q11EdgeS003G012082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (820360293643469758612787628431638272800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 820360293643469758612787628431638272799999999 rfl
  have hInt45 : (2 : Int) * 820360293643469758612787628431638272800000000 ≤ (886351162627991913848092160036358351827436841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1018332900597036224318701223245798509882310523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G012082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G012082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 886351162627991913848092160036358351827436841 : Int) - (Nat.log2 25636259176358429956649613388488696025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G012082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G012082F03LogDown_exact : rdn (q11EdgeS003G012082F03LogArgument / pow2z q11EdgeS003G012082F03LogK) = q11EdgeS003G012082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G012082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G012082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F03LogArgument = N3.frac (886351162627991913848092160036358351827436841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (820360293643469758612787628431638272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (886351162627991913848092160036358351827436841 : Int) * 1 * (820360293643469758612787628431638272800000000 : Int) = (886351162627991913848092160036358351827436841 : Int) * 25636259176358429956649613388488696025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F03LogArgument / pow2z q11EdgeS003G012082F03LogK) = N3.frac (886351162627991913848092160036358351827436841) (820360293643469758612787628431638272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (820360293643469758612787628431638272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1187957799949 : Int) * 820360293643469758612787628431638272800000000 ≤ (886351162627991913848092160036358351827436841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41543304920081624025982859763297218541295616 rfl
  have hInt18 : (886351162627991913848092160036358351827436841 : Int) * 1099511627776 < ((1187957799949 : Int)+1) * 820360293643469758612787628431638272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778816988723388134586804768668341054258704383 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082F03LogArgument / pow2z q11EdgeS003G012082F03LogK)) = N3.frac (1187957799949) 1099511627776 := root129_rdn_cert (1187957799949 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082F03LogDown = N3.frac (1187957799949) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1187957799949 : Int) * 1099511627776 = (1187957799949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082F03LogArgument / pow2z q11EdgeS003G012082F03LogK)) = q11EdgeS003G012082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082F03LogUp_exact : rup (q11EdgeS003G012082F03LogArgument / pow2z q11EdgeS003G012082F03LogK) = q11EdgeS003G012082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G012082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G012082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F03LogArgument = N3.frac (886351162627991913848092160036358351827436841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (820360293643469758612787628431638272800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (886351162627991913848092160036358351827436841 : Int) * 1 * (820360293643469758612787628431638272800000000 : Int) = (886351162627991913848092160036358351827436841 : Int) * 25636259176358429956649613388488696025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F03LogArgument / pow2z q11EdgeS003G012082F03LogK) = N3.frac (886351162627991913848092160036358351827436841) (820360293643469758612787628431638272800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (820360293643469758612787628431638272800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1187957799950 : Int)-1) * 820360293643469758612787628431638272800000000 < (886351162627991913848092160036358351827436841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41543304920081624025982859763297218541295615 rfl
  have hInt18 : (886351162627991913848092160036358351827436841 : Int) * 1099511627776 ≤ (1187957799950 : Int) * 820360293643469758612787628431638272800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 778816988723388134586804768668341054258704384 rfl
  have hBridge19 : (rup (q11EdgeS003G012082F03LogArgument / pow2z q11EdgeS003G012082F03LogK)) = N3.frac (1187957799950) 1099511627776 := root129_rup_cert (1187957799950 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082F03LogUp = N3.frac (593978899975) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1187957799950 : Int) * 549755813888 = (593978899975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082F03LogArgument / pow2z q11EdgeS003G012082F03LogK)) = q11EdgeS003G012082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082F03LogY_exact : logCoordinate q11EdgeS003G012082F03LogDown = q11EdgeS003G012082F03LogY := by
  have hBridge1 : q11EdgeS003G012082F03LogDown = N3.frac (1187957799949) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1187957799949 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (88446172173 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082F03LogDown - (1 : Rat)) = N3.frac (88446172173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1187957799949 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2287469427725 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082F03LogDown + (1 : Rat)) = N3.frac (2287469427725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88446172173 : Int) * 1099511627776 * (2287469427725 : Int) = (88446172173 : Int) * 1099511627776 * (2287469427725 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082F03LogDown - (1 : Rat)) / (q11EdgeS003G012082F03LogDown + (1 : Rat))) = N3.frac (88446172173) (2287469427725) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082F03LogDown = ((q11EdgeS003G012082F03LogDown - (1 : Rat)) / (q11EdgeS003G012082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082F03LogDown = N3.frac (88446172173) (2287469427725) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt23 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88446172173 : Int) * 2287469427725 = (88446172173 : Int) * 2287469427725 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082F03LogDown = q11EdgeS003G012082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082F03LogH0 : Rat := ((302176214237455248914077460616100954007125518278212774832950686669023982697959001105534746576429433980574544972694412904172668 : Rat) / 302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125)
def q11EdgeS003G012082F03LogH1 : Rat := ((57772734165631019432691780446598688411539280682709231208241869217841562475003250517997324427726172301 : Rat) / 173162707232309172634377883538511013770868850461463545432182448402279837682829341663019981536865234375)
def q11EdgeS003G012082F03LogH2 : Rat := ((2208597489840162102905489788236201914826153719212077952361127905040594977248 : Rat) / 11031193824975887481973636207036173229061242210757667615942990786317626953125)
def q11EdgeS003G012082F03LogH3 : Rat := ((301522133630096898444864885204666333832654295957287 : Rat) / 2108200532593915451096572940822406459063805623828125)
def q11EdgeS003G012082F03LogH4 : Rat := ((57628084738890432621309236 : Rat) / 518019121894877360868886875)
def q11EdgeS003G012082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082F03LogP1 : Rat := ((7822725372055959541929 : Rat) / 5232516382776538998675625)
def q11EdgeS003G012082F03LogP2 : Rat := ((61195032246608050640910103715508903509041041 : Rat) / 27379227696024875988267181049641642325503969140625)
def q11EdgeS003G012082F03LogP3 : Rat := ((478711931399323404660958899784331933643662941993479249364421308089 : Rat) / 143262257467219317947709561130339912065730418321528150856402477744384765625)
def q11EdgeS003G012082F03LogP4 : Rat := ((3744831971663399161671759252897454708965929535246540584706201037784648914898827422363681 : Rat) / 749622109230775639109860967699181877795969049616725304901222720356189773518741738800952301025390625)
def q11EdgeS003G012082F03LogP5 : Rat := ((29294792078817616747508558768778917727696361690461038733269002295212770571811539464199552855949027399206280649 : Rat) / 3922409967441537752296043914334565862514962982789685989503878517550907879401804342569889312118820951823163356876373291015625)
def q11EdgeS003G012082F03LogP6 : Rat := ((229165113264070517436943251964805978967858760170772644032816268572222434271700034039762672945420430846959675590517580111297856831921 : Rat) / 20524074414603837224672850479546851588963879808835282176239190263894261935734086924936999925180556411291974977288179545901131298737585544586181640625)
theorem q11EdgeS003G012082F03LogH6_exact : hsum (q11EdgeS003G012082F03LogY ^ 2) 6 0 = q11EdgeS003G012082F03LogH6 := by
  have hBridge1 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt2 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge6 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge8 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082F03LogH5_exact : hsum (q11EdgeS003G012082F03LogY ^ 2) 5 1 = q11EdgeS003G012082F03LogH5 := by
  have hBridge1 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt2 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge6 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge8 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7822725372055959541929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5232516382776538998675625 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH6)) = q11EdgeS003G012082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F03LogY ^ 2) 5 0 q11EdgeS003G012082F03LogH6 q11EdgeS003G012082F03LogH5 q11EdgeS003G012082F03LogH6_exact hBridge32
theorem q11EdgeS003G012082F03LogH4_exact : hsum (q11EdgeS003G012082F03LogY ^ 2) 4 2 = q11EdgeS003G012082F03LogH4 := by
  have hBridge1 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt2 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge6 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge8 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F03LogH4 = N3.frac (57628084738890432621309236) (518019121894877360868886875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57557680210541928985431875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7822725372055959541929 : Int) * (1 : Int) * (57557680210541928985431875 : Int) = (7822725372055959541929 : Int) * 5232516382776538998675625 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH5) = N3.frac (7822725372055959541929) (57557680210541928985431875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57557680210541928985431875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (518019121894877360868886875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57557680210541928985431875 + (7822725372055959541929 : Int) * 9) * (518019121894877360868886875 : Int) = (57628084738890432621309236 : Int) * 9 * 57557680210541928985431875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH5)) = N3.frac (57628084738890432621309236) (518019121894877360868886875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (518019121894877360868886875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (518019121894877360868886875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57628084738890432621309236 : Int) * 518019121894877360868886875 = (57628084738890432621309236 : Int) * 518019121894877360868886875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH5)) = q11EdgeS003G012082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F03LogY ^ 2) 4 1 q11EdgeS003G012082F03LogH5 q11EdgeS003G012082F03LogH4 q11EdgeS003G012082F03LogH5_exact hBridge32
theorem q11EdgeS003G012082F03LogH3_exact : hsum (q11EdgeS003G012082F03LogY ^ 2) 3 3 = q11EdgeS003G012082F03LogH3 := by
  have hBridge1 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt2 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge6 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge8 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F03LogH3 = N3.frac (301522133630096898444864885204666333832654295957287) (2108200532593915451096572940822406459063805623828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F03LogH4 = N3.frac (57628084738890432621309236) (518019121894877360868886875) := rfl
  have hInt19 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (518019121894877360868886875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (301171504656273635870938991546058065580543660546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7822725372055959541929 : Int) * (57628084738890432621309236 : Int) * (301171504656273635870938991546058065580543660546875 : Int) = (50089853403323224846556236944038321730090772916 : Int) * 5232516382776538998675625 * 518019121894877360868886875 := rfl
  have hBridge23 : ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH4) = N3.frac (50089853403323224846556236944038321730090772916) (301171504656273635870938991546058065580543660546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (301171504656273635870938991546058065580543660546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2108200532593915451096572940822406459063805623828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 301171504656273635870938991546058065580543660546875 + (50089853403323224846556236944038321730090772916 : Int) * 7) * (2108200532593915451096572940822406459063805623828125 : Int) = (301522133630096898444864885204666333832654295957287 : Int) * 7 * 301171504656273635870938991546058065580543660546875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH4)) = N3.frac (301522133630096898444864885204666333832654295957287) (2108200532593915451096572940822406459063805623828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2108200532593915451096572940822406459063805623828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2108200532593915451096572940822406459063805623828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (301522133630096898444864885204666333832654295957287 : Int) * 2108200532593915451096572940822406459063805623828125 = (301522133630096898444864885204666333832654295957287 : Int) * 2108200532593915451096572940822406459063805623828125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH4)) = q11EdgeS003G012082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F03LogY ^ 2) 3 2 q11EdgeS003G012082F03LogH4 q11EdgeS003G012082F03LogH3 q11EdgeS003G012082F03LogH4_exact hBridge32
theorem q11EdgeS003G012082F03LogH2_exact : hsum (q11EdgeS003G012082F03LogY ^ 2) 2 4 = q11EdgeS003G012082F03LogH2 := by
  have hBridge1 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt2 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge6 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge8 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F03LogH2 = N3.frac (2208597489840162102905489788236201914826153719212077952361127905040594977248) (11031193824975887481973636207036173229061242210757667615942990786317626953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F03LogH3 = N3.frac (301522133630096898444864885204666333832654295957287) (2108200532593915451096572940822406459063805623828125) := rfl
  have hInt19 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2108200532593915451096572940822406459063805623828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11031193824975887481973636207036173229061242210757667615942990786317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7822725372055959541929 : Int) * (301522133630096898444864885204666333832654295957287 : Int) * (11031193824975887481973636207036173229061242210757667615942990786317626953125 : Int) = (2358724844984606510762546828967269013905277060544429172529747777069586623 : Int) * 5232516382776538998675625 * 2108200532593915451096572940822406459063805623828125 := rfl
  have hBridge23 : ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH3) = N3.frac (2358724844984606510762546828967269013905277060544429172529747777069586623) (11031193824975887481973636207036173229061242210757667615942990786317626953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11031193824975887481973636207036173229061242210757667615942990786317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11031193824975887481973636207036173229061242210757667615942990786317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11031193824975887481973636207036173229061242210757667615942990786317626953125 + (2358724844984606510762546828967269013905277060544429172529747777069586623 : Int) * 5) * (11031193824975887481973636207036173229061242210757667615942990786317626953125 : Int) = (2208597489840162102905489788236201914826153719212077952361127905040594977248 : Int) * 5 * 11031193824975887481973636207036173229061242210757667615942990786317626953125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH3)) = N3.frac (2208597489840162102905489788236201914826153719212077952361127905040594977248) (11031193824975887481973636207036173229061242210757667615942990786317626953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11031193824975887481973636207036173229061242210757667615942990786317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11031193824975887481973636207036173229061242210757667615942990786317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2208597489840162102905489788236201914826153719212077952361127905040594977248 : Int) * 11031193824975887481973636207036173229061242210757667615942990786317626953125 = (2208597489840162102905489788236201914826153719212077952361127905040594977248 : Int) * 11031193824975887481973636207036173229061242210757667615942990786317626953125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH3)) = q11EdgeS003G012082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F03LogY ^ 2) 2 3 q11EdgeS003G012082F03LogH3 q11EdgeS003G012082F03LogH2 q11EdgeS003G012082F03LogH3_exact hBridge32
theorem q11EdgeS003G012082F03LogH1_exact : hsum (q11EdgeS003G012082F03LogY ^ 2) 1 5 = q11EdgeS003G012082F03LogH1 := by
  have hBridge1 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt2 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge6 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge8 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F03LogH1 = N3.frac (57772734165631019432691780446598688411539280682709231208241869217841562475003250517997324427726172301) (173162707232309172634377883538511013770868850461463545432182448402279837682829341663019981536865234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F03LogH2 = N3.frac (2208597489840162102905489788236201914826153719212077952361127905040594977248) (11031193824975887481973636207036173229061242210757667615942990786317626953125) := rfl
  have hInt19 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11031193824975887481973636207036173229061242210757667615942990786317626953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57720902410769724211459294512837004590289616820487848477394149467426612560943113887673327178955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7822725372055959541929 : Int) * (2208597489840162102905489788236201914826153719212077952361127905040594977248 : Int) * (57720902410769724211459294512837004590289616820487848477394149467426612560943113887673327178955078125 : Int) = (17277251620431740410828644587227940416554620740460910282573250138316638020045543441332416257031392 : Int) * 5232516382776538998675625 * 11031193824975887481973636207036173229061242210757667615942990786317626953125 := rfl
  have hBridge23 : ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH2) = N3.frac (17277251620431740410828644587227940416554620740460910282573250138316638020045543441332416257031392) (57720902410769724211459294512837004590289616820487848477394149467426612560943113887673327178955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57720902410769724211459294512837004590289616820487848477394149467426612560943113887673327178955078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (173162707232309172634377883538511013770868850461463545432182448402279837682829341663019981536865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57720902410769724211459294512837004590289616820487848477394149467426612560943113887673327178955078125 + (17277251620431740410828644587227940416554620740460910282573250138316638020045543441332416257031392 : Int) * 3) * (173162707232309172634377883538511013770868850461463545432182448402279837682829341663019981536865234375 : Int) = (57772734165631019432691780446598688411539280682709231208241869217841562475003250517997324427726172301 : Int) * 3 * 57720902410769724211459294512837004590289616820487848477394149467426612560943113887673327178955078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH2)) = N3.frac (57772734165631019432691780446598688411539280682709231208241869217841562475003250517997324427726172301) (173162707232309172634377883538511013770868850461463545432182448402279837682829341663019981536865234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (173162707232309172634377883538511013770868850461463545432182448402279837682829341663019981536865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173162707232309172634377883538511013770868850461463545432182448402279837682829341663019981536865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57772734165631019432691780446598688411539280682709231208241869217841562475003250517997324427726172301 : Int) * 173162707232309172634377883538511013770868850461463545432182448402279837682829341663019981536865234375 = (57772734165631019432691780446598688411539280682709231208241869217841562475003250517997324427726172301 : Int) * 173162707232309172634377883538511013770868850461463545432182448402279837682829341663019981536865234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH2)) = q11EdgeS003G012082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F03LogY ^ 2) 1 4 q11EdgeS003G012082F03LogH2 q11EdgeS003G012082F03LogH1 q11EdgeS003G012082F03LogH2_exact hBridge32
theorem q11EdgeS003G012082F03LogH0_exact : hsum (q11EdgeS003G012082F03LogY ^ 2) 0 6 = q11EdgeS003G012082F03LogH0 := by
  have hBridge1 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt2 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge6 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge8 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F03LogH0 = N3.frac (302176214237455248914077460616100954007125518278212774832950686669023982697959001105534746576429433980574544972694412904172668) (302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F03LogH1 = N3.frac (57772734165631019432691780446598688411539280682709231208241869217841562475003250517997324427726172301) (173162707232309172634377883538511013770868850461463545432182448402279837682829341663019981536865234375) := rfl
  have hInt19 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (173162707232309172634377883538511013770868850461463545432182448402279837682829341663019981536865234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7822725372055959541929 : Int) * (57772734165631019432691780446598688411539280682709231208241869217841562475003250517997324427726172301 : Int) * (302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125 : Int) = (150646744456841987282079212339382593473368603406953641152040817604075984020066727653269543280220690190966493213669495969543 : Int) * 5232516382776538998675625 * 173162707232309172634377883538511013770868850461463545432182448402279837682829341663019981536865234375 := rfl
  have hBridge23 : ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH1) = N3.frac (150646744456841987282079212339382593473368603406953641152040817604075984020066727653269543280220690190966493213669495969543) (302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125 + (150646744456841987282079212339382593473368603406953641152040817604075984020066727653269543280220690190966493213669495969543 : Int) * 1) * (302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125 : Int) = (302176214237455248914077460616100954007125518278212774832950686669023982697959001105534746576429433980574544972694412904172668 : Int) * 1 * 302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH1)) = N3.frac (302176214237455248914077460616100954007125518278212774832950686669023982697959001105534746576429433980574544972694412904172668) (302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (302176214237455248914077460616100954007125518278212774832950686669023982697959001105534746576429433980574544972694412904172668 : Int) * 302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125 = (302176214237455248914077460616100954007125518278212774832950686669023982697959001105534746576429433980574544972694412904172668 : Int) * 302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082F03LogY ^ 2) * q11EdgeS003G012082F03LogH1)) = q11EdgeS003G012082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F03LogY ^ 2) 0 5 q11EdgeS003G012082F03LogH1 q11EdgeS003G012082F03LogH0 q11EdgeS003G012082F03LogH1_exact hBridge32
theorem q11EdgeS003G012082F03LogP0_exact : (q11EdgeS003G012082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082F03LogP0 := by
  have hBridge1 : q11EdgeS003G012082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082F03LogP1_exact : (q11EdgeS003G012082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082F03LogP1 := by
  have hBridge1 : q11EdgeS003G012082F03LogP1 = N3.frac (7822725372055959541929) (5232516382776538998675625) := rfl
  have hBridge2 : q11EdgeS003G012082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt4 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge8 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge10 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7822725372055959541929 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 1 * 5232516382776538998675625 := rfl
  have hBridge15 : (q11EdgeS003G012082F03LogP0 * (q11EdgeS003G012082F03LogY ^ 2)) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7822725372055959541929 : Int) * 5232516382776538998675625 = (7822725372055959541929 : Int) * 5232516382776538998675625 := rfl
  have hBridge19 : (q11EdgeS003G012082F03LogP0 * (q11EdgeS003G012082F03LogY ^ 2)) = q11EdgeS003G012082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F03LogY ^ 2) 0 q11EdgeS003G012082F03LogP0 q11EdgeS003G012082F03LogP1 q11EdgeS003G012082F03LogP0_exact hBridge19
theorem q11EdgeS003G012082F03LogP2_exact : (q11EdgeS003G012082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082F03LogP2 := by
  have hBridge1 : q11EdgeS003G012082F03LogP2 = N3.frac (61195032246608050640910103715508903509041041) (27379227696024875988267181049641642325503969140625) := rfl
  have hBridge2 : q11EdgeS003G012082F03LogP1 = N3.frac (7822725372055959541929) (5232516382776538998675625) := rfl
  have hBridge3 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt4 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge8 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge10 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge9.trans hBridge8
  have hInt11 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27379227696024875988267181049641642325503969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7822725372055959541929 : Int) * (7822725372055959541929 : Int) * (27379227696024875988267181049641642325503969140625 : Int) = (61195032246608050640910103715508903509041041 : Int) * 5232516382776538998675625 * 5232516382776538998675625 := rfl
  have hBridge15 : (q11EdgeS003G012082F03LogP1 * (q11EdgeS003G012082F03LogY ^ 2)) = N3.frac (61195032246608050640910103715508903509041041) (27379227696024875988267181049641642325503969140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27379227696024875988267181049641642325503969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27379227696024875988267181049641642325503969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61195032246608050640910103715508903509041041 : Int) * 27379227696024875988267181049641642325503969140625 = (61195032246608050640910103715508903509041041 : Int) * 27379227696024875988267181049641642325503969140625 := rfl
  have hBridge19 : (q11EdgeS003G012082F03LogP1 * (q11EdgeS003G012082F03LogY ^ 2)) = q11EdgeS003G012082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F03LogY ^ 2) 1 q11EdgeS003G012082F03LogP1 q11EdgeS003G012082F03LogP2 q11EdgeS003G012082F03LogP1_exact hBridge19
theorem q11EdgeS003G012082F03LogP3_exact : (q11EdgeS003G012082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082F03LogP3 := by
  have hBridge1 : q11EdgeS003G012082F03LogP3 = N3.frac (478711931399323404660958899784331933643662941993479249364421308089) (143262257467219317947709561130339912065730418321528150856402477744384765625) := rfl
  have hBridge2 : q11EdgeS003G012082F03LogP2 = N3.frac (61195032246608050640910103715508903509041041) (27379227696024875988267181049641642325503969140625) := rfl
  have hBridge3 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt4 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge8 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge10 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge9.trans hBridge8
  have hInt11 : (27379227696024875988267181049641642325503969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143262257467219317947709561130339912065730418321528150856402477744384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61195032246608050640910103715508903509041041 : Int) * (7822725372055959541929 : Int) * (143262257467219317947709561130339912065730418321528150856402477744384765625 : Int) = (478711931399323404660958899784331933643662941993479249364421308089 : Int) * 27379227696024875988267181049641642325503969140625 * 5232516382776538998675625 := rfl
  have hBridge15 : (q11EdgeS003G012082F03LogP2 * (q11EdgeS003G012082F03LogY ^ 2)) = N3.frac (478711931399323404660958899784331933643662941993479249364421308089) (143262257467219317947709561130339912065730418321528150856402477744384765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (143262257467219317947709561130339912065730418321528150856402477744384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143262257467219317947709561130339912065730418321528150856402477744384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (478711931399323404660958899784331933643662941993479249364421308089 : Int) * 143262257467219317947709561130339912065730418321528150856402477744384765625 = (478711931399323404660958899784331933643662941993479249364421308089 : Int) * 143262257467219317947709561130339912065730418321528150856402477744384765625 := rfl
  have hBridge19 : (q11EdgeS003G012082F03LogP2 * (q11EdgeS003G012082F03LogY ^ 2)) = q11EdgeS003G012082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F03LogY ^ 2) 2 q11EdgeS003G012082F03LogP2 q11EdgeS003G012082F03LogP3 q11EdgeS003G012082F03LogP2_exact hBridge19
theorem q11EdgeS003G012082F03LogP4_exact : (q11EdgeS003G012082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082F03LogP4 := by
  have hBridge1 : q11EdgeS003G012082F03LogP4 = N3.frac (3744831971663399161671759252897454708965929535246540584706201037784648914898827422363681) (749622109230775639109860967699181877795969049616725304901222720356189773518741738800952301025390625) := rfl
  have hBridge2 : q11EdgeS003G012082F03LogP3 = N3.frac (478711931399323404660958899784331933643662941993479249364421308089) (143262257467219317947709561130339912065730418321528150856402477744384765625) := rfl
  have hBridge3 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt4 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge8 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge10 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge9.trans hBridge8
  have hInt11 : (143262257467219317947709561130339912065730418321528150856402477744384765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (749622109230775639109860967699181877795969049616725304901222720356189773518741738800952301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (478711931399323404660958899784331933643662941993479249364421308089 : Int) * (7822725372055959541929 : Int) * (749622109230775639109860967699181877795969049616725304901222720356189773518741738800952301025390625 : Int) = (3744831971663399161671759252897454708965929535246540584706201037784648914898827422363681 : Int) * 143262257467219317947709561130339912065730418321528150856402477744384765625 * 5232516382776538998675625 := rfl
  have hBridge15 : (q11EdgeS003G012082F03LogP3 * (q11EdgeS003G012082F03LogY ^ 2)) = N3.frac (3744831971663399161671759252897454708965929535246540584706201037784648914898827422363681) (749622109230775639109860967699181877795969049616725304901222720356189773518741738800952301025390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (749622109230775639109860967699181877795969049616725304901222720356189773518741738800952301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (749622109230775639109860967699181877795969049616725304901222720356189773518741738800952301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3744831971663399161671759252897454708965929535246540584706201037784648914898827422363681 : Int) * 749622109230775639109860967699181877795969049616725304901222720356189773518741738800952301025390625 = (3744831971663399161671759252897454708965929535246540584706201037784648914898827422363681 : Int) * 749622109230775639109860967699181877795969049616725304901222720356189773518741738800952301025390625 := rfl
  have hBridge19 : (q11EdgeS003G012082F03LogP3 * (q11EdgeS003G012082F03LogY ^ 2)) = q11EdgeS003G012082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F03LogY ^ 2) 3 q11EdgeS003G012082F03LogP3 q11EdgeS003G012082F03LogP4 q11EdgeS003G012082F03LogP3_exact hBridge19
theorem q11EdgeS003G012082F03LogP5_exact : (q11EdgeS003G012082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082F03LogP5 := by
  have hBridge1 : q11EdgeS003G012082F03LogP5 = N3.frac (29294792078817616747508558768778917727696361690461038733269002295212770571811539464199552855949027399206280649) (3922409967441537752296043914334565862514962982789685989503878517550907879401804342569889312118820951823163356876373291015625) := rfl
  have hBridge2 : q11EdgeS003G012082F03LogP4 = N3.frac (3744831971663399161671759252897454708965929535246540584706201037784648914898827422363681) (749622109230775639109860967699181877795969049616725304901222720356189773518741738800952301025390625) := rfl
  have hBridge3 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt4 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge8 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge10 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge9.trans hBridge8
  have hInt11 : (749622109230775639109860967699181877795969049616725304901222720356189773518741738800952301025390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3922409967441537752296043914334565862514962982789685989503878517550907879401804342569889312118820951823163356876373291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3744831971663399161671759252897454708965929535246540584706201037784648914898827422363681 : Int) * (7822725372055959541929 : Int) * (3922409967441537752296043914334565862514962982789685989503878517550907879401804342569889312118820951823163356876373291015625 : Int) = (29294792078817616747508558768778917727696361690461038733269002295212770571811539464199552855949027399206280649 : Int) * 749622109230775639109860967699181877795969049616725304901222720356189773518741738800952301025390625 * 5232516382776538998675625 := rfl
  have hBridge15 : (q11EdgeS003G012082F03LogP4 * (q11EdgeS003G012082F03LogY ^ 2)) = N3.frac (29294792078817616747508558768778917727696361690461038733269002295212770571811539464199552855949027399206280649) (3922409967441537752296043914334565862514962982789685989503878517550907879401804342569889312118820951823163356876373291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3922409967441537752296043914334565862514962982789685989503878517550907879401804342569889312118820951823163356876373291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3922409967441537752296043914334565862514962982789685989503878517550907879401804342569889312118820951823163356876373291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29294792078817616747508558768778917727696361690461038733269002295212770571811539464199552855949027399206280649 : Int) * 3922409967441537752296043914334565862514962982789685989503878517550907879401804342569889312118820951823163356876373291015625 = (29294792078817616747508558768778917727696361690461038733269002295212770571811539464199552855949027399206280649 : Int) * 3922409967441537752296043914334565862514962982789685989503878517550907879401804342569889312118820951823163356876373291015625 := rfl
  have hBridge19 : (q11EdgeS003G012082F03LogP4 * (q11EdgeS003G012082F03LogY ^ 2)) = q11EdgeS003G012082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F03LogY ^ 2) 4 q11EdgeS003G012082F03LogP4 q11EdgeS003G012082F03LogP5 q11EdgeS003G012082F03LogP4_exact hBridge19
theorem q11EdgeS003G012082F03LogP6_exact : (q11EdgeS003G012082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082F03LogP6 := by
  have hBridge1 : q11EdgeS003G012082F03LogP6 = N3.frac (229165113264070517436943251964805978967858760170772644032816268572222434271700034039762672945420430846959675590517580111297856831921) (20524074414603837224672850479546851588963879808835282176239190263894261935734086924936999925180556411291974977288179545901131298737585544586181640625) := rfl
  have hBridge2 : q11EdgeS003G012082F03LogP5 = N3.frac (29294792078817616747508558768778917727696361690461038733269002295212770571811539464199552855949027399206280649) (3922409967441537752296043914334565862514962982789685989503878517550907879401804342569889312118820951823163356876373291015625) := rfl
  have hBridge3 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hInt4 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge8 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge10 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge9.trans hBridge8
  have hInt11 : (3922409967441537752296043914334565862514962982789685989503878517550907879401804342569889312118820951823163356876373291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20524074414603837224672850479546851588963879808835282176239190263894261935734086924936999925180556411291974977288179545901131298737585544586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29294792078817616747508558768778917727696361690461038733269002295212770571811539464199552855949027399206280649 : Int) * (7822725372055959541929 : Int) * (20524074414603837224672850479546851588963879808835282176239190263894261935734086924936999925180556411291974977288179545901131298737585544586181640625 : Int) = (229165113264070517436943251964805978967858760170772644032816268572222434271700034039762672945420430846959675590517580111297856831921 : Int) * 3922409967441537752296043914334565862514962982789685989503878517550907879401804342569889312118820951823163356876373291015625 * 5232516382776538998675625 := rfl
  have hBridge15 : (q11EdgeS003G012082F03LogP5 * (q11EdgeS003G012082F03LogY ^ 2)) = N3.frac (229165113264070517436943251964805978967858760170772644032816268572222434271700034039762672945420430846959675590517580111297856831921) (20524074414603837224672850479546851588963879808835282176239190263894261935734086924936999925180556411291974977288179545901131298737585544586181640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20524074414603837224672850479546851588963879808835282176239190263894261935734086924936999925180556411291974977288179545901131298737585544586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20524074414603837224672850479546851588963879808835282176239190263894261935734086924936999925180556411291974977288179545901131298737585544586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (229165113264070517436943251964805978967858760170772644032816268572222434271700034039762672945420430846959675590517580111297856831921 : Int) * 20524074414603837224672850479546851588963879808835282176239190263894261935734086924936999925180556411291974977288179545901131298737585544586181640625 = (229165113264070517436943251964805978967858760170772644032816268572222434271700034039762672945420430846959675590517580111297856831921 : Int) * 20524074414603837224672850479546851588963879808835282176239190263894261935734086924936999925180556411291974977288179545901131298737585544586181640625 := rfl
  have hBridge19 : (q11EdgeS003G012082F03LogP5 * (q11EdgeS003G012082F03LogY ^ 2)) = q11EdgeS003G012082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F03LogY ^ 2) 5 q11EdgeS003G012082F03LogP5 q11EdgeS003G012082F03LogP6 q11EdgeS003G012082F03LogP5_exact hBridge19
def q11EdgeS003G012082F03LogPositive : QI := ⟨((243480355617 : Rat) / 68719476736), ((1947842844937 : Rat) / 549755813888)⟩
theorem q11EdgeS003G012082F03LogPositive_exact : logPos q11EdgeS003G012082F03LogArgument q11EdgeS003G012082F03LogK = q11EdgeS003G012082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082F03LogArgument q11EdgeS003G012082F03LogK q11EdgeS003G012082F03LogDown q11EdgeS003G012082F03LogUp q11EdgeS003G012082F03LogY q11EdgeS003G012082F03LogH0 q11EdgeS003G012082F03LogP6 q11EdgeS003G012082F03LogPositive
    q11EdgeS003G012082F03LogDown_exact q11EdgeS003G012082F03LogUp_exact q11EdgeS003G012082F03LogY_exact q11EdgeS003G012082F03LogH0_exact q11EdgeS003G012082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F03LogDown = N3.frac (1187957799949) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082F03LogUp = N3.frac (593978899975) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G012082F03LogY = N3.frac (88446172173) (2287469427725) := rfl
  have hBridge7 : q11EdgeS003G012082F03LogH0 = N3.frac (302176214237455248914077460616100954007125518278212774832950686669023982697959001105534746576429433980574544972694412904172668) (302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125) := rfl
  have hBridge8 : q11EdgeS003G012082F03LogP6 = N3.frac (229165113264070517436943251964805978967858760170772644032816268572222434271700034039762672945420430846959675590517580111297856831921) (20524074414603837224672850479546851588963879808835282176239190263894261935734086924936999925180556411291974977288179545901131298737585544586181640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1187957799949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187957799948 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2287469427725 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2287469427724 rfl
  have hInt15 : (0 : Int) * 2287469427725 ≤ (88446172173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88446172173 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G012082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88446172173 : Int) * (302176214237455248914077460616100954007125518278212774832950686669023982697959001105534746576429433980574544972694412904172668 : Int) * (690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625 : Int) = (26726329471031300850837066365110291634063777858456665597603237746747071039569854867475223538932800021430832942116061627437608744048767564 : Int) * 2287469427725 * 302025567492998406926795381403761571413652149674805821191798645851419906713938934377881477033149213290383578479480743408203125 := rfl
  have hBridge21 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogH0) = N3.frac (26726329471031300850837066365110291634063777858456665597603237746747071039569854867475223538932800021430832942116061627437608744048767564) (690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (26726329471031300850837066365110291634063777858456665597603237746747071039569854867475223538932800021430832942116061627437608744048767564 : Int) * (690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625 : Int) = (53452658942062601701674132730220583268127555716913331195206475493494142079139709734950447077865600042861665884232123254875217488097535128 : Int) * 1 * 690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogH0)) = N3.frac (53452658942062601701674132730220583268127555716913331195206475493494142079139709734950447077865600042861665884232123254875217488097535128) (690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20524074414603837224672850479546851588963879808835282176239190263894261935734086924936999925180556411291974977288179545901131298737585544586181640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (46948192755759153918911457536793528421532713072012125318470753145667599080044902545961044250531135191435133729182411938269511181353350820622785389423370361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88446172173 : Int) * (229165113264070517436943251964805978967858760170772644032816268572222434271700034039762672945420430846959675590517580111297856831921 : Int) * (46948192755759153918911457536793528421532713072012125318470753145667599080044902545961044250531135191435133729182411938269511181353350820622785389423370361328125 : Int) = (20268777063799027000041081534109750152331052735210472156564908752214194306847957072090810099389344458562035680867143336707170747841989088334333 : Int) * 2287469427725 * 20524074414603837224672850479546851588963879808835282176239190263894261935734086924936999925180556411291974977288179545901131298737585544586181640625 := rfl
  have hBridge31 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogP6) = N3.frac (20268777063799027000041081534109750152331052735210472156564908752214194306847957072090810099389344458562035680867143336707170747841989088334333) (46948192755759153918911457536793528421532713072012125318470753145667599080044902545961044250531135191435133729182411938269511181353350820622785389423370361328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2287469427725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88446172173 : Int) * (88446172173 : Int) * (5232516382776538998675625 : Int) = (7822725372055959541929 : Int) * 2287469427725 * 2287469427725 := rfl
  have hBridge36 : (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) = N3.frac (7822725372055959541929) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G012082F03LogY ^ 2) = (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogY) := pow_two q11EdgeS003G012082F03LogY
  have hBridge38 : (q11EdgeS003G012082F03LogY ^ 2) = N3.frac (7822725372055959541929) (5232516382776538998675625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5232516382776538998675625 - (7822725372055959541929 : Int) * 1) * (5232516382776538998675625 : Int) = (5224693657404483039133696 : Int) * 1 * 5232516382776538998675625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G012082F03LogY ^ 2)) = N3.frac (5224693657404483039133696) (5232516382776538998675625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (46948192755759153918911457536793528421532713072012125318470753145667599080044902545961044250531135191435133729182411938269511181353350820622785389423370361328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5232516382776538998675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (46878004190301138163480902928241000736467901127796112775192260781442094676115880948633250679502877577897551422798446686346675236286926684160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5224693657404483039133696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20268777063799027000041081534109750152331052735210472156564908752214194306847957072090810099389344458562035680867143336707170747841989088334333 : Int) * 5232516382776538998675625 * (46878004190301138163480902928241000736467901127796112775192260781442094676115880948633250679502877577897551422798446686346675236286926684160000000000000000000000 : Int) = (20268777063799027000041081534109750152331052735210472156564908752214194306847957072090810099389344458562035680867143336707170747841989088334333 : Int) * 46948192755759153918911457536793528421532713072012125318470753145667599080044902545961044250531135191435133729182411938269511181353350820622785389423370361328125 * (5224693657404483039133696 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogP6) / ((1 : Rat) - (q11EdgeS003G012082F03LogY ^ 2))) = N3.frac (20268777063799027000041081534109750152331052735210472156564908752214194306847957072090810099389344458562035680867143336707170747841989088334333) (46878004190301138163480902928241000736467901127796112775192260781442094676115880948633250679502877577897551422798446686346675236286926684160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (46878004190301138163480902928241000736467901127796112775192260781442094676115880948633250679502877577897551422798446686346675236286926684160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23439002095150569081740451464120500368233950563898056387596130390721047338057940474316625339751438788948775711399223343173337618143463342080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20268777063799027000041081534109750152331052735210472156564908752214194306847957072090810099389344458562035680867143336707170747841989088334333 : Int) * (23439002095150569081740451464120500368233950563898056387596130390721047338057940474316625339751438788948775711399223343173337618143463342080000000000000000000000 : Int) = (20268777063799027000041081534109750152331052735210472156564908752214194306847957072090810099389344458562035680867143336707170747841989088334333 : Int) * 1 * 46878004190301138163480902928241000736467901127796112775192260781442094676115880948633250679502877577897551422798446686346675236286926684160000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogP6) / ((1 : Rat) - (q11EdgeS003G012082F03LogY ^ 2)))) = N3.frac (20268777063799027000041081534109750152331052735210472156564908752214194306847957072090810099389344458562035680867143336707170747841989088334333) (23439002095150569081740451464120500368233950563898056387596130390721047338057940474316625339751438788948775711399223343173337618143463342080000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G012082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G012082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G012082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G012082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((593978899975 : Int) * 1099511627776 - (1187957799949 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G012082F03LogUp - q11EdgeS003G012082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1187957799949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1187957799949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1187957799949 : Int) = (1 : Int) * 1099511627776 * (1187957799949 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G012082F03LogUp - q11EdgeS003G012082F03LogDown) / q11EdgeS003G012082F03LogDown) = N3.frac (1) (1187957799949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23439002095150569081740451464120500368233950563898056387596130390721047338057940474316625339751438788948775711399223343173337618143463342080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1804803161326593819294014762737278528354014193420150341844902040085520645030461416522380151160860786749055729777740197424346996597046677340160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((53452658942062601701674132730220583268127555716913331195206475493494142079139709734950447077865600042861665884232123254875217488097535128 : Int) * 23439002095150569081740451464120500368233950563898056387596130390721047338057940474316625339751438788948775711399223343173337618143463342080000000000000000000000 - (20268777063799027000041081534109750152331052735210472156564908752214194306847957072090810099389344458562035680867143336707170747841989088334333 : Int) * 690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625) * (1804803161326593819294014762737278528354014193420150341844902040085520645030461416522380151160860786749055729777740197424346996597046677340160000000000000000000000 : Int) = (139636884072999748212462496242983570898507913939157001165993944842175569472051972946238614960518250260820600539629680101811256480315694206873711171302531222492903 : Int) * 690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625 * 23439002095150569081740451464120500368233950563898056387596130390721047338057940474316625339751438788948775711399223343173337618143463342080000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogP6) / ((1 : Rat) - (q11EdgeS003G012082F03LogY ^ 2))))) = N3.frac (139636884072999748212462496242983570898507913939157001165993944842175569472051972946238614960518250260820600539629680101811256480315694206873711171302531222492903) (1804803161326593819294014762737278528354014193420150341844902040085520645030461416522380151160860786749055729777740197424346996597046677340160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G012082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1804803161326593819294014762737278528354014193420150341844902040085520645030461416522380151160860786749055729777740197424346996597046677340160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1804803161326593819294014762737278528354014193420150341844902040085520645030461416522380151160860786749055729777740197424346996597046677340160000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((139636884072999748212462496242983570898507913939157001165993944842175569472051972946238614960518250260820600539629680101811256480315694206873711171302531222492903 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1804803161326593819294014762737278528354014193420150341844902040085520645030461416522380151160860786749055729777740197424346996597046677340160000000000000000000000) * (1804803161326593819294014762737278528354014193420150341844902040085520645030461416522380151160860786749055729777740197424346996597046677340160000000000000000000000 : Int) = (6394607997769022895486838836267886438999639150383410250538422020384813516443985671368320364610661503034604459212353223903325554072951425133922473973440800023926503 : Int) * 1804803161326593819294014762737278528354014193420150341844902040085520645030461416522380151160860786749055729777740197424346996597046677340160000000000000000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogP6) / ((1 : Rat) - (q11EdgeS003G012082F03LogY ^ 2))))) + ((q11EdgeS003G012082F03LogK : Rat) * L2.lo)) = N3.frac (6394607997769022895486838836267886438999639150383410250538422020384813516443985671368320364610661503034604459212353223903325554072951425133922473973440800023926503) (1804803161326593819294014762737278528354014193420150341844902040085520645030461416522380151160860786749055729777740197424346996597046677340160000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23439002095150569081740451464120500368233950563898056387596130390721047338057940474316625339751438788948775711399223343173337618143463342080000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((53452658942062601701674132730220583268127555716913331195206475493494142079139709734950447077865600042861665884232123254875217488097535128 : Int) * 23439002095150569081740451464120500368233950563898056387596130390721047338057940474316625339751438788948775711399223343173337618143463342080000000000000000000000 + (20268777063799027000041081534109750152331052735210472156564908752214194306847957072090810099389344458562035680867143336707170747841989088334333 : Int) * 690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625) * (360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000 : Int) = (27927376814599950266770832813606745780966894038411704924995213212917656316609584157444907643020727872561071169117745344072950266771153611955601267793770165196037 : Int) * 690874252031527428837173307067835588923933602068844116652102325889177439389606779501968871166895561779887688510195441779119968414306640625 * 23439002095150569081740451464120500368233950563898056387596130390721047338057940474316625339751438788948775711399223343173337618143463342080000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogP6) / ((1 : Rat) - (q11EdgeS003G012082F03LogY ^ 2))))) = N3.frac (27927376814599950266770832813606745780966894038411704924995213212917656316609584157444907643020727872561071169117745344072950266771153611955601267793770165196037) (360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1187957799949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((27927376814599950266770832813606745780966894038411704924995213212917656316609584157444907643020727872561071169117745344072950266771153611955601267793770165196037 : Int) * 1187957799949 + (1 : Int) * 360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000) * (360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000 : Int) = (27927376814903799976146717292867686751252003236024064057417476347283637858941954202630892495015437834214508997796623057757873083796135865523601267793770165196037 : Int) * 360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000 * 1187957799949 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogP6) / ((1 : Rat) - (q11EdgeS003G012082F03LogY ^ 2))))) + ((q11EdgeS003G012082F03LogUp - q11EdgeS003G012082F03LogDown) / q11EdgeS003G012082F03LogDown)) = N3.frac (27927376814903799976146717292867686751252003236024064057417476347283637858941954202630892495015437834214508997796623057757873083796135865523601267793770165196037) (360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G012082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((27927376814903799976146717292867686751252003236024064057417476347283637858941954202630892495015437834214508997796623057757873083796135865523601267793770165196037 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000) * (360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000 : Int) = (1278921599554108429432826788459174854190772265287611992460257105649231377595173595927132763070074549805493660883502192604809788332101022248357700824818470602822917 : Int) * 360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogP6) / ((1 : Rat) - (q11EdgeS003G012082F03LogY ^ 2))))) + ((q11EdgeS003G012082F03LogUp - q11EdgeS003G012082F03LogDown) / q11EdgeS003G012082F03LogDown)) + ((q11EdgeS003G012082F03LogK : Rat) * L2.hi)) = N3.frac (1278921599554108429432826788459174854190772265287611992460257105649231377595173595927132763070074549805493660883502192604809788332101022248357700824818470602822917) (360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1804803161326593819294014762737278528354014193420150341844902040085520645030461416522380151160860786749055729777740197424346996597046677340160000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3895685689872 : Int) * 1804803161326593819294014762737278528354014193420150341844902040085520645030461416522380151160860786749055729777740197424346996597046677340160000000000000000000000 ≤ (6394607997769022895486838836267886438999639150383410250538422020384813516443985671368320364610661503034604459212353223903325554072951425133922473973440800023926503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 688386669411687874750060516988675580223031459490542806927271461741716771935263029580658013868865801112457829174165451130906489891498543467368625879129060517347328 rfl
  have hInt114 : (6394607997769022895486838836267886438999639150383410250538422020384813516443985671368320364610661503034604459212353223903325554072951425133922473973440800023926503 : Int) * 1099511627776 < ((3895685689872 : Int)+1) * 1804803161326593819294014762737278528354014193420150341844902040085520645030461416522380151160860786749055729777740197424346996597046677340160000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116416491914905944543954245748602948130982733929607534917630578343803873095198386941722137291994985636597900603574746293440506705548133872791374120870939482652671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogP6) / ((1 : Rat) - (q11EdgeS003G012082F03LogY ^ 2))))) + ((q11EdgeS003G012082F03LogK : Rat) * L2.lo))) = N3.frac (3895685689872) 1099511627776 := root129_rdn_cert (3895685689872 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3895685689874 : Int)-1) * 360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000 < (1278921599554108429432826788459174854190772265287611992460257105649231377595173595927132763070074549805493660883502192604809788332101022248357700824818470602822917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110803678557850869001491336031873792334754275989132500123478472148810314237564263826212245706977747164976102173390422946133324708637718961038432220629451346542591 rfl
  have hInt118 : (1278921599554108429432826788459174854190772265287611992460257105649231377595173595927132763070074549805493660883502192604809788332101022248357700824818470602822917 : Int) * 1099511627776 ≤ (3895685689874 : Int) * 360960632265318763858802952547455705670802838684030068368980408017104129006092283304476030232172157349811145955548039484869399319409335468032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250156953707467894857311616515581913336048562694897568245501935868293814768528019478263784525194410184835043782157616538736074610771616506993567779370548653457408 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogP6) / ((1 : Rat) - (q11EdgeS003G012082F03LogY ^ 2))))) + ((q11EdgeS003G012082F03LogUp - q11EdgeS003G012082F03LogDown) / q11EdgeS003G012082F03LogDown)) + ((q11EdgeS003G012082F03LogK : Rat) * L2.hi))) = N3.frac (3895685689874) 1099511627776 := root129_rup_cert (3895685689874 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G012082F03LogPositive.lo = N3.frac (243480355617) (68719476736) := rfl
  have hBridge121 : q11EdgeS003G012082F03LogPositive.hi = N3.frac (1947842844937) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3895685689872 : Int) * 68719476736 = (243480355617 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogP6) / ((1 : Rat) - (q11EdgeS003G012082F03LogY ^ 2))))) + ((q11EdgeS003G012082F03LogK : Rat) * L2.lo))) = q11EdgeS003G012082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3895685689874 : Int) * 549755813888 = (1947842844937 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082F03LogY * q11EdgeS003G012082F03LogP6) / ((1 : Rat) - (q11EdgeS003G012082F03LogY ^ 2))))) + ((q11EdgeS003G012082F03LogUp - q11EdgeS003G012082F03LogDown) / q11EdgeS003G012082F03LogDown)) + ((q11EdgeS003G012082F03LogK : Rat) * L2.hi))) = q11EdgeS003G012082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G012082F03LogValue : QI := ⟨((243480355617 : Rat) / 68719476736), ((1947842844937 : Rat) / 549755813888)⟩
theorem q11EdgeS003G012082F03LogValue_exact : logI q11EdgeS003G012082F03LogArgument = q11EdgeS003G012082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082F03LogArgument q11EdgeS003G012082F03LogK q11EdgeS003G012082F03LogPositive q11EdgeS003G012082F03LogValue q11EdgeS003G012082F03LogK_exact q11EdgeS003G012082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F03LogArgument = N3.frac (886351162627991913848092160036358351827436841) (25636259176358429956649613388488696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt7 : (0 : Int) * 25636259176358429956649613388488696025000000 < (886351162627991913848092160036358351827436841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 886351162627991913848092160036358351827436840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082F03LogPositive.lo = N3.frac (243480355617) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G012082F03LogPositive.hi = N3.frac (1947842844937) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G012082F03LogValue.lo = N3.frac (243480355617) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G012082F03LogValue.hi = N3.frac (1947842844937) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (243480355617 : Int) * 68719476736 = (243480355617 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G012082F03LogPositive.lo = q11EdgeS003G012082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1947842844937 : Int) * 549755813888 = (1947842844937 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G012082F03LogPositive.hi = q11EdgeS003G012082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082F03AtanMagnitude : Rat := ((29743795000377680614221 : Rat) / 1287564213350000000000)
def q11EdgeS003G012082F03AtanReduced : Rat := ((1287564213350000000000 : Rat) / 29743795000377680614221)
def q11EdgeS003G012082F03AtanRatio : Rat := ((1287564213350000000000 : Rat) / 29743795000377680614221)
def q11EdgeS003G012082F03AtanDown : Rat := ((47596207009 : Rat) / 1099511627776)
def q11EdgeS003G012082F03AtanUp : Rat := ((23798103505 : Rat) / 549755813888)
def q11EdgeS003G012082F03AtanIndex : Nat := 0
theorem q11EdgeS003G012082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082F03AtanArgument = q11EdgeS003G012082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082F03AtanArgument = N3.frac (29743795000377680614221) (1287564213350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (0 : Int) * 1287564213350000000000 ≤ (29743795000377680614221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29743795000377680614221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082F03AtanMagnitude = N3.frac (29743795000377680614221) (1287564213350000000000) := rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29743795000377680614221 : Int) * 1287564213350000000000 = (29743795000377680614221 : Int) * 1287564213350000000000 := rfl
  have hBridge11 : q11EdgeS003G012082F03AtanArgument = q11EdgeS003G012082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082F03AtanMagnitude = q11EdgeS003G012082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G012082F03AtanMagnitude = N3.frac (29743795000377680614221) (1287564213350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (1 : Int) * 1287564213350000000000 < (29743795000377680614221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28456230787027680614220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29743795000377680614221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29743795000377680614221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1287564213350000000000 * (29743795000377680614221 : Int) = (1287564213350000000000 : Int) * 1 * (29743795000377680614221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082F03AtanMagnitude) = N3.frac (1287564213350000000000) (29743795000377680614221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082F03AtanReduced = N3.frac (1287564213350000000000) (29743795000377680614221) := rfl
  have hInt14 : (29743795000377680614221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29743795000377680614221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1287564213350000000000 : Int) * 29743795000377680614221 = (1287564213350000000000 : Int) * 29743795000377680614221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082F03AtanMagnitude) = q11EdgeS003G012082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082F03AtanIndex_exact : atIdx q11EdgeS003G012082F03AtanReduced = q11EdgeS003G012082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G012082F03AtanReduced = N3.frac (1287564213350000000000) (29743795000377680614221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29743795000377680614221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29743795000377680614220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1287564213350000000000 : Int) * 8 < (1 : Int) * 29743795000377680614221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19443281293577680614220 rfl
  have hBridge13 : q11EdgeS003G012082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G012082F03AtanIndex]
theorem q11EdgeS003G012082F03AtanRatio_exact : (q11EdgeS003G012082F03AtanReduced - (q11EdgeS003G012082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082F03AtanReduced * ((q11EdgeS003G012082F03AtanIndex : Rat) / 4)) = q11EdgeS003G012082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G012082F03AtanReduced = N3.frac (1287564213350000000000) (29743795000377680614221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G012082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G012082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G012082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29743795000377680614221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29743795000377680614221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1287564213350000000000 : Int) * 1 - (0 : Int) * 29743795000377680614221) * (29743795000377680614221 : Int) = (1287564213350000000000 : Int) * 29743795000377680614221 * 1 := rfl
  have hBridge16 : (q11EdgeS003G012082F03AtanReduced - ((q11EdgeS003G012082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1287564213350000000000) (29743795000377680614221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29743795000377680614221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1287564213350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29743795000377680614221 * 1 := rfl
  have hBridge22 : (q11EdgeS003G012082F03AtanReduced * ((q11EdgeS003G012082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082F03AtanReduced * ((q11EdgeS003G012082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29743795000377680614221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29743795000377680614221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1287564213350000000000 : Int) * 1 * (29743795000377680614221 : Int) = (1287564213350000000000 : Int) * 29743795000377680614221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082F03AtanReduced - ((q11EdgeS003G012082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082F03AtanReduced * ((q11EdgeS003G012082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1287564213350000000000) (29743795000377680614221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082F03AtanRatio = N3.frac (1287564213350000000000) (29743795000377680614221) := rfl
  have hInt35 : (29743795000377680614221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29743795000377680614221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1287564213350000000000 : Int) * 29743795000377680614221 = (1287564213350000000000 : Int) * 29743795000377680614221 := rfl
  have hBridge38 : ((q11EdgeS003G012082F03AtanReduced - ((q11EdgeS003G012082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082F03AtanReduced * ((q11EdgeS003G012082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082F03AtanDown_exact : rdn q11EdgeS003G012082F03AtanRatio = q11EdgeS003G012082F03AtanDown := by
  have hBridge1 : q11EdgeS003G012082F03AtanRatio = N3.frac (1287564213350000000000) (29743795000377680614221) := rfl
  have hInt2 : 0 < (29743795000377680614221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (47596207009 : Int) * 29743795000377680614221 ≤ (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15348130311851014725011 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 < ((47596207009 : Int)+1) * 29743795000377680614221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14395664688526665889209 rfl
  have hBridge5 : (rdn q11EdgeS003G012082F03AtanRatio) = N3.frac (47596207009) 1099511627776 := root129_rdn_cert (47596207009 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47596207009 : Int) * 1099511627776 = (47596207009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082F03AtanRatio) = q11EdgeS003G012082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082F03AtanUp_exact : rup q11EdgeS003G012082F03AtanRatio = q11EdgeS003G012082F03AtanUp := by
  have hBridge1 : q11EdgeS003G012082F03AtanRatio = N3.frac (1287564213350000000000) (29743795000377680614221) := rfl
  have hInt2 : 0 < (29743795000377680614221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((47596207010 : Int)-1) * 29743795000377680614221 < (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15348130311851014725010 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 ≤ (47596207010 : Int) * 29743795000377680614221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14395664688526665889210 rfl
  have hBridge5 : (rup q11EdgeS003G012082F03AtanRatio) = N3.frac (47596207010) 1099511627776 := root129_rup_cert (47596207010 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082F03AtanUp = N3.frac (23798103505) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (47596207010 : Int) * 549755813888 = (23798103505 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082F03AtanRatio) = q11EdgeS003G012082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082F03AtanH0 : Rat := ((8941913216510620363553767456505731166311258750154319295515488839055624092744244573470420524743837310552458898374556125001733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G012082F03AtanH1 : Rat := ((2464294922709520831610460227656091176933310759057741453526648371549773889499343580849732985506316347 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G012082F03AtanH2 : Rat := ((1222788513168604284261194010917130153702809589689772098095941605005246191493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G012082F03AtanH3 : Rat := ((144478105571688803642542464024078978781264546552255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G012082F03AtanH4 : Rat := ((13277795425466128695233207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G012082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082F03AtanP1 : Rat := ((2265398921643580726081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G012082F03AtanP2 : Rat := ((5132032274183898406294784068184947153618561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G012082F03AtanP3 : Rat := ((11626100379776256662484222444036505581775088635893128734898389441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G012082F03AtanP4 : Rat := ((26337755263265156188517811815410092263303493711220476572479138113403903601196283710721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G012082F03AtanP5 : Rat := ((59665522371913427422040592002545238029161130472521216334731309426306152784587640225554864462785694144014401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G012082F03AtanP6 : Rat := ((135166210040633619397420761682317391708602937598446277435155862226654741192491978967810820062836958450147403674965698975700292481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G012082F03AtanH6_exact : hsum (-q11EdgeS003G012082F03AtanDown ^ 2) 6 0 = q11EdgeS003G012082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47596207009 : Int) * (47596207009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03AtanDown ^ 2) = (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) := pow_two q11EdgeS003G012082F03AtanDown
  have hBridge8 : (q11EdgeS003G012082F03AtanDown ^ 2) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F03AtanDown ^ 2)) = N3.frac (-2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082F03AtanH5_exact : hsum (-q11EdgeS003G012082F03AtanDown ^ 2) 5 1 = q11EdgeS003G012082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47596207009 : Int) * (47596207009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03AtanDown ^ 2) = (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) := pow_two q11EdgeS003G012082F03AtanDown
  have hBridge8 : (q11EdgeS003G012082F03AtanDown ^ 2) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F03AtanDown ^ 2)) = N3.frac (-2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2265398921643580726081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH6)) = q11EdgeS003G012082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F03AtanDown ^ 2) 5 0 q11EdgeS003G012082F03AtanH6 q11EdgeS003G012082F03AtanH5 q11EdgeS003G012082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6c653a2bbd4f5ddd : q11EdgeS003G012082F03AtanH4 = N3.frac (13277795425466128695233207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanH4_exact : hsum (-q11EdgeS003G012082F03AtanDown ^ 2) 4 2 = q11EdgeS003G012082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47596207009 : Int) * (47596207009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03AtanDown ^ 2) = (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) := pow_two q11EdgeS003G012082F03AtanDown
  have hBridge8 : (q11EdgeS003G012082F03AtanDown ^ 2) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F03AtanDown ^ 2)) = N3.frac (-2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F03AtanH4 = N3.frac (13277795425466128695233207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c653a2bbd4f5ddd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2265398921643580726081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2265398921643580726081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH5) = N3.frac (-2265398921643580726081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2265398921643580726081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13277795425466128695233207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH5)) = N3.frac (13277795425466128695233207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13277795425466128695233207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13277795425466128695233207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH5)) = q11EdgeS003G012082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F03AtanDown ^ 2) 4 1 q11EdgeS003G012082F03AtanH5 q11EdgeS003G012082F03AtanH4 q11EdgeS003G012082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1dca242d7d5dd99d : q11EdgeS003G012082F03AtanH3 = N3.frac (144478105571688803642542464024078978781264546552255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanH3_exact : hsum (-q11EdgeS003G012082F03AtanDown ^ 2) 3 3 = q11EdgeS003G012082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47596207009 : Int) * (47596207009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03AtanDown ^ 2) = (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) := pow_two q11EdgeS003G012082F03AtanDown
  have hBridge8 : (q11EdgeS003G012082F03AtanDown ^ 2) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F03AtanDown ^ 2)) = N3.frac (-2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F03AtanH3 = N3.frac (144478105571688803642542464024078978781264546552255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dca242d7d5dd99d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F03AtanH4 = N3.frac (13277795425466128695233207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c653a2bbd4f5ddd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2265398921643580726081 : Int) * (13277795425466128695233207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-30079503438655037088904916404720023524682171767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH4) = N3.frac (-30079503438655037088904916404720023524682171767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-30079503438655037088904916404720023524682171767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144478105571688803642542464024078978781264546552255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH4)) = N3.frac (144478105571688803642542464024078978781264546552255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144478105571688803642542464024078978781264546552255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144478105571688803642542464024078978781264546552255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH4)) = q11EdgeS003G012082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F03AtanDown ^ 2) 3 2 q11EdgeS003G012082F03AtanH4 q11EdgeS003G012082F03AtanH3 q11EdgeS003G012082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_45ad5ab907655d90 : q11EdgeS003G012082F03AtanH2 = N3.frac (1222788513168604284261194010917130153702809589689772098095941605005246191493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanH2_exact : hsum (-q11EdgeS003G012082F03AtanDown ^ 2) 2 4 = q11EdgeS003G012082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47596207009 : Int) * (47596207009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03AtanDown ^ 2) = (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) := pow_two q11EdgeS003G012082F03AtanDown
  have hBridge8 : (q11EdgeS003G012082F03AtanDown ^ 2) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F03AtanDown ^ 2)) = N3.frac (-2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F03AtanH2 = N3.frac (1222788513168604284261194010917130153702809589689772098095941605005246191493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45ad5ab907655d90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F03AtanH3 = N3.frac (144478105571688803642542464024078978781264546552255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dca242d7d5dd99d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2265398921643580726081 : Int) * (144478105571688803642542464024078978781264546552255 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-327300544563211228006231419542475553127350169006367976466298498107862655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH3) = N3.frac (-327300544563211228006231419542475553127350169006367976466298498107862655) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-327300544563211228006231419542475553127350169006367976466298498107862655 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222788513168604284261194010917130153702809589689772098095941605005246191493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH3)) = N3.frac (1222788513168604284261194010917130153702809589689772098095941605005246191493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222788513168604284261194010917130153702809589689772098095941605005246191493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222788513168604284261194010917130153702809589689772098095941605005246191493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH3)) = q11EdgeS003G012082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F03AtanDown ^ 2) 2 3 q11EdgeS003G012082F03AtanH3 q11EdgeS003G012082F03AtanH2 q11EdgeS003G012082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2f8d9f589593f5cf : q11EdgeS003G012082F03AtanH1 = N3.frac (2464294922709520831610460227656091176933310759057741453526648371549773889499343580849732985506316347) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanH1_exact : hsum (-q11EdgeS003G012082F03AtanDown ^ 2) 1 5 = q11EdgeS003G012082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47596207009 : Int) * (47596207009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03AtanDown ^ 2) = (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) := pow_two q11EdgeS003G012082F03AtanDown
  have hBridge8 : (q11EdgeS003G012082F03AtanDown ^ 2) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F03AtanDown ^ 2)) = N3.frac (-2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F03AtanH1 = N3.frac (2464294922709520831610460227656091176933310759057741453526648371549773889499343580849732985506316347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f8d9f589593f5cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F03AtanH2 = N3.frac (1222788513168604284261194010917130153702809589689772098095941605005246191493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_45ad5ab907655d90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2265398921643580726081 : Int) * (1222788513168604284261194010917130153702809589689772098095941605005246191493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2770103779130313555789842969741515432812964264192495762184685484889893777296254426788224905428933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH2) = N3.frac (-2770103779130313555789842969741515432812964264192495762184685484889893777296254426788224905428933) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2770103779130313555789842969741515432812964264192495762184685484889893777296254426788224905428933 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464294922709520831610460227656091176933310759057741453526648371549773889499343580849732985506316347 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH2)) = N3.frac (2464294922709520831610460227656091176933310759057741453526648371549773889499343580849732985506316347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464294922709520831610460227656091176933310759057741453526648371549773889499343580849732985506316347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464294922709520831610460227656091176933310759057741453526648371549773889499343580849732985506316347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH2)) = q11EdgeS003G012082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F03AtanDown ^ 2) 1 4 q11EdgeS003G012082F03AtanH2 q11EdgeS003G012082F03AtanH1 q11EdgeS003G012082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_809f3967e89a1242 : q11EdgeS003G012082F03AtanH0 = N3.frac (8941913216510620363553767456505731166311258750154319295515488839055624092744244573470420524743837310552458898374556125001733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanH0_exact : hsum (-q11EdgeS003G012082F03AtanDown ^ 2) 0 6 = q11EdgeS003G012082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47596207009 : Int) * (47596207009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F03AtanDown ^ 2) = (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) := pow_two q11EdgeS003G012082F03AtanDown
  have hBridge8 : (q11EdgeS003G012082F03AtanDown ^ 2) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F03AtanDown ^ 2)) = N3.frac (-2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F03AtanH0 = N3.frac (8941913216510620363553767456505731166311258750154319295515488839055624092744244573470420524743837310552458898374556125001733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_809f3967e89a1242
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F03AtanH1 = N3.frac (2464294922709520831610460227656091176933310759057741453526648371549773889499343580849732985506316347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f8d9f589593f5cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2265398921643580726081 : Int) * (2464294922709520831610460227656091176933310759057741453526648371549773889499343580849732985506316347 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5582611060517899603992474484704978241171821998940176442745831357719917544110165921300624371840275372945592511013939546107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH1) = N3.frac (-5582611060517899603992474484704978241171821998940176442745831357719917544110165921300624371840275372945592511013939546107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5582611060517899603992474484704978241171821998940176442745831357719917544110165921300624371840275372945592511013939546107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8941913216510620363553767456505731166311258750154319295515488839055624092744244573470420524743837310552458898374556125001733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH1)) = N3.frac (8941913216510620363553767456505731166311258750154319295515488839055624092744244573470420524743837310552458898374556125001733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8941913216510620363553767456505731166311258750154319295515488839055624092744244573470420524743837310552458898374556125001733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8941913216510620363553767456505731166311258750154319295515488839055624092744244573470420524743837310552458898374556125001733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082F03AtanDown ^ 2)) * q11EdgeS003G012082F03AtanH1)) = q11EdgeS003G012082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F03AtanDown ^ 2) 0 5 q11EdgeS003G012082F03AtanH1 q11EdgeS003G012082F03AtanH0 q11EdgeS003G012082F03AtanH1_exact hBridge33
theorem q11EdgeS003G012082F03AtanP0_exact : (q11EdgeS003G012082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G012082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_51c0d5f19bb469c1 : q11EdgeS003G012082F03AtanP1 = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanP1_exact : (q11EdgeS003G012082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G012082F03AtanP1 = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51c0d5f19bb469c1
  have hBridge2 : q11EdgeS003G012082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47596207009 : Int) * (47596207009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F03AtanDown ^ 2) = (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) := pow_two q11EdgeS003G012082F03AtanDown
  have hBridge10 : (q11EdgeS003G012082F03AtanDown ^ 2) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2265398921643580726081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F03AtanP0 * (q11EdgeS003G012082F03AtanDown ^ 2)) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2265398921643580726081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2265398921643580726081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F03AtanP0 * (q11EdgeS003G012082F03AtanDown ^ 2)) = q11EdgeS003G012082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F03AtanDown ^ 2) 0 q11EdgeS003G012082F03AtanP0 q11EdgeS003G012082F03AtanP1 q11EdgeS003G012082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3d6b936f9ee3c1f3 : q11EdgeS003G012082F03AtanP2 = N3.frac (5132032274183898406294784068184947153618561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanP2_exact : (q11EdgeS003G012082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G012082F03AtanP2 = N3.frac (5132032274183898406294784068184947153618561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d6b936f9ee3c1f3
  have hBridge2 : q11EdgeS003G012082F03AtanP1 = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_51c0d5f19bb469c1
  have hBridge3 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47596207009 : Int) * (47596207009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F03AtanDown ^ 2) = (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) := pow_two q11EdgeS003G012082F03AtanDown
  have hBridge10 : (q11EdgeS003G012082F03AtanDown ^ 2) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2265398921643580726081 : Int) * (2265398921643580726081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5132032274183898406294784068184947153618561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F03AtanP1 * (q11EdgeS003G012082F03AtanDown ^ 2)) = N3.frac (5132032274183898406294784068184947153618561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5132032274183898406294784068184947153618561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5132032274183898406294784068184947153618561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F03AtanP1 * (q11EdgeS003G012082F03AtanDown ^ 2)) = q11EdgeS003G012082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F03AtanDown ^ 2) 1 q11EdgeS003G012082F03AtanP1 q11EdgeS003G012082F03AtanP2 q11EdgeS003G012082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f37dd1c643573d11 : q11EdgeS003G012082F03AtanP3 = N3.frac (11626100379776256662484222444036505581775088635893128734898389441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanP3_exact : (q11EdgeS003G012082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G012082F03AtanP3 = N3.frac (11626100379776256662484222444036505581775088635893128734898389441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f37dd1c643573d11
  have hBridge2 : q11EdgeS003G012082F03AtanP2 = N3.frac (5132032274183898406294784068184947153618561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3d6b936f9ee3c1f3
  have hBridge3 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47596207009 : Int) * (47596207009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F03AtanDown ^ 2) = (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) := pow_two q11EdgeS003G012082F03AtanDown
  have hBridge10 : (q11EdgeS003G012082F03AtanDown ^ 2) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5132032274183898406294784068184947153618561 : Int) * (2265398921643580726081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (11626100379776256662484222444036505581775088635893128734898389441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F03AtanP2 * (q11EdgeS003G012082F03AtanDown ^ 2)) = N3.frac (11626100379776256662484222444036505581775088635893128734898389441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11626100379776256662484222444036505581775088635893128734898389441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (11626100379776256662484222444036505581775088635893128734898389441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F03AtanP2 * (q11EdgeS003G012082F03AtanDown ^ 2)) = q11EdgeS003G012082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F03AtanDown ^ 2) 2 q11EdgeS003G012082F03AtanP2 q11EdgeS003G012082F03AtanP3 q11EdgeS003G012082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3ba6e335dcb501aa : q11EdgeS003G012082F03AtanP4 = N3.frac (26337755263265156188517811815410092263303493711220476572479138113403903601196283710721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanP4_exact : (q11EdgeS003G012082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G012082F03AtanP4 = N3.frac (26337755263265156188517811815410092263303493711220476572479138113403903601196283710721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ba6e335dcb501aa
  have hBridge2 : q11EdgeS003G012082F03AtanP3 = N3.frac (11626100379776256662484222444036505581775088635893128734898389441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f37dd1c643573d11
  have hBridge3 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47596207009 : Int) * (47596207009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F03AtanDown ^ 2) = (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) := pow_two q11EdgeS003G012082F03AtanDown
  have hBridge10 : (q11EdgeS003G012082F03AtanDown ^ 2) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11626100379776256662484222444036505581775088635893128734898389441 : Int) * (2265398921643580726081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (26337755263265156188517811815410092263303493711220476572479138113403903601196283710721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F03AtanP3 * (q11EdgeS003G012082F03AtanDown ^ 2)) = N3.frac (26337755263265156188517811815410092263303493711220476572479138113403903601196283710721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26337755263265156188517811815410092263303493711220476572479138113403903601196283710721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (26337755263265156188517811815410092263303493711220476572479138113403903601196283710721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F03AtanP3 * (q11EdgeS003G012082F03AtanDown ^ 2)) = q11EdgeS003G012082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F03AtanDown ^ 2) 3 q11EdgeS003G012082F03AtanP3 q11EdgeS003G012082F03AtanP4 q11EdgeS003G012082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_03b663b6d5e3ccba : q11EdgeS003G012082F03AtanP5 = N3.frac (59665522371913427422040592002545238029161130472521216334731309426306152784587640225554864462785694144014401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanP5_exact : (q11EdgeS003G012082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G012082F03AtanP5 = N3.frac (59665522371913427422040592002545238029161130472521216334731309426306152784587640225554864462785694144014401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03b663b6d5e3ccba
  have hBridge2 : q11EdgeS003G012082F03AtanP4 = N3.frac (26337755263265156188517811815410092263303493711220476572479138113403903601196283710721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3ba6e335dcb501aa
  have hBridge3 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47596207009 : Int) * (47596207009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F03AtanDown ^ 2) = (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) := pow_two q11EdgeS003G012082F03AtanDown
  have hBridge10 : (q11EdgeS003G012082F03AtanDown ^ 2) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26337755263265156188517811815410092263303493711220476572479138113403903601196283710721 : Int) * (2265398921643580726081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (59665522371913427422040592002545238029161130472521216334731309426306152784587640225554864462785694144014401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F03AtanP4 * (q11EdgeS003G012082F03AtanDown ^ 2)) = N3.frac (59665522371913427422040592002545238029161130472521216334731309426306152784587640225554864462785694144014401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59665522371913427422040592002545238029161130472521216334731309426306152784587640225554864462785694144014401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (59665522371913427422040592002545238029161130472521216334731309426306152784587640225554864462785694144014401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F03AtanP4 * (q11EdgeS003G012082F03AtanDown ^ 2)) = q11EdgeS003G012082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F03AtanDown ^ 2) 4 q11EdgeS003G012082F03AtanP4 q11EdgeS003G012082F03AtanP5 q11EdgeS003G012082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7fe6756b1be58799 : q11EdgeS003G012082F03AtanP6 = N3.frac (135166210040633619397420761682317391708602937598446277435155862226654741192491978967810820062836958450147403674965698975700292481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanP6_exact : (q11EdgeS003G012082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G012082F03AtanP6 = N3.frac (135166210040633619397420761682317391708602937598446277435155862226654741192491978967810820062836958450147403674965698975700292481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7fe6756b1be58799
  have hBridge2 : q11EdgeS003G012082F03AtanP5 = N3.frac (59665522371913427422040592002545238029161130472521216334731309426306152784587640225554864462785694144014401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_03b663b6d5e3ccba
  have hBridge3 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47596207009 : Int) * (47596207009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2265398921643580726081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F03AtanDown ^ 2) = (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanDown) := pow_two q11EdgeS003G012082F03AtanDown
  have hBridge10 : (q11EdgeS003G012082F03AtanDown ^ 2) = N3.frac (2265398921643580726081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59665522371913427422040592002545238029161130472521216334731309426306152784587640225554864462785694144014401 : Int) * (2265398921643580726081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (135166210040633619397420761682317391708602937598446277435155862226654741192491978967810820062836958450147403674965698975700292481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F03AtanP5 * (q11EdgeS003G012082F03AtanDown ^ 2)) = N3.frac (135166210040633619397420761682317391708602937598446277435155862226654741192491978967810820062836958450147403674965698975700292481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (135166210040633619397420761682317391708602937598446277435155862226654741192491978967810820062836958450147403674965698975700292481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (135166210040633619397420761682317391708602937598446277435155862226654741192491978967810820062836958450147403674965698975700292481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F03AtanP5 * (q11EdgeS003G012082F03AtanDown ^ 2)) = q11EdgeS003G012082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F03AtanDown ^ 2) 5 q11EdgeS003G012082F03AtanP5 q11EdgeS003G012082F03AtanP6 q11EdgeS003G012082F03AtanP5_exact hBridge19
def q11EdgeS003G012082F03AtanSeries : QI := ⟨((514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227 : Rat) / (3465 * 2 ^ 520)), ((514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G012082F03AtanShifted : QI := ⟨((514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227 : Rat) / (3465 * 2 ^ 520)), ((514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G012082F03AtanPositive : QI := ⟨((346515120630757670225342679133027781453429819514242229655193863407338170499390801739058264113494844534180192148928439658629252059481029205949601284382829956009420881903057639 : Rat) / (66089630126953125 * 2 ^ 520)), ((346515120630963985498929099586342531307254740794973742362095831678721992991866734162313136227129130418338183503140821479739519157403652290066793605046823164790785752357307673 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS003G012082F03AtanValue : QI := ⟨((839771157935 : Rat) / 549755813888), ((52485697371 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_5102e7f42d7d56c6 : q11EdgeS003G012082F03AtanSeries.lo = N3.frac (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_840f49ad708a2b87 : q11EdgeS003G012082F03AtanSeries.hi = N3.frac (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanSeries_exact : atser q11EdgeS003G012082F03AtanRatio = q11EdgeS003G012082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082F03AtanRatio q11EdgeS003G012082F03AtanDown q11EdgeS003G012082F03AtanUp q11EdgeS003G012082F03AtanH0 q11EdgeS003G012082F03AtanP6 q11EdgeS003G012082F03AtanSeries
    q11EdgeS003G012082F03AtanDown_exact q11EdgeS003G012082F03AtanUp_exact q11EdgeS003G012082F03AtanH0_exact q11EdgeS003G012082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F03AtanDown = N3.frac (47596207009) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082F03AtanUp = N3.frac (23798103505) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G012082F03AtanH0 = N3.frac (8941913216510620363553767456505731166311258750154319295515488839055624092744244573470420524743837310552458898374556125001733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_809f3967e89a1242
  have hBridge7 : q11EdgeS003G012082F03AtanP6 = N3.frac (135166210040633619397420761682317391708602937598446277435155862226654741192491978967810820062836958450147403674965698975700292481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7fe6756b1be58799
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (47596207009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47596207009 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G012082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (47596207009 : Int) * (8941913216510620363553767456505731166311258750154319295515488839055624092744244573470420524743837310552458898374556125001733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (425601152509552523470715954761694184386653678399707591884838252149520568383942879612223044833990087330072653880999466944071364351746597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanH0) = N3.frac (425601152509552523470715954761694184386653678399707591884838252149520568383942879612223044833990087330072653880999466944071364351746597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47596207009 : Int) * (135166210040633619397420761682317391708602937598446277435155862226654741192491978967810820062836958450147403674965698975700292481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6433398913715972050364556413706033670603605624121158337569123992719742739369167747523997939260838262209147631877554759421810381667522199329 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanP6) = N3.frac (6433398913715972050364556413706033670603605624121158337569123992719742739369167747523997939260838262209147631877554759421810381667522199329) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6433398913715972050364556413706033670603605624121158337569123992719742739369167747523997939260838262209147631877554759421810381667522199329 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (494876839516613234643427416438925666969508124932396795197624922516903287643782134424922918404679866323780587067504212263216183205194015333 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanP6) / (13 : Rat)) = N3.frac (494876839516613234643427416438925666969508124932396795197624922516903287643782134424922918404679866323780587067504212263216183205194015333) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((425601152509552523470715954761694184386653678399707591884838252149520568383942879612223044833990087330072653880999466944071364351746597 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (494876839516613234643427416438925666969508124932396795197624922516903287643782134424922918404679866323780587067504212263216183205194015333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanH0) - ((q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanP6) / (13 : Rat))) = N3.frac (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((425601152509552523470715954761694184386653678399707591884838252149520568383942879612223044833990087330072653880999466944071364351746597 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (494876839516613234643427416438925666969508124932396795197624922516903287643782134424922918404679866323780587067504212263216183205194015333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (514520222126541576596043871136720473004906082249573345261544957592441705399805097697268202430651618448869034103364750451092618621628320787995613969877146011917 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanH0) + ((q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanP6) / (13 : Rat))) = N3.frac (514520222126541576596043871136720473004906082249573345261544957592441705399805097697268202430651618448869034103364750451092618621628320787995613969877146011917) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23798103505 : Int) * 1099511627776 - (47596207009 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G012082F03AtanUp - q11EdgeS003G012082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((514520222126541576596043871136720473004906082249573345261544957592441705399805097697268202430651618448869034103364750451092618621628320787995613969877146011917 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanH0) + ((q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G012082F03AtanUp - q11EdgeS003G012082F03AtanDown)) = N3.frac (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G012082F03AtanSeries.lo = N3.frac (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5102e7f42d7d56c6
  have hBridge52 : q11EdgeS003G012082F03AtanSeries.hi = N3.frac (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_840f49ad708a2b87
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanH0) - ((q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanP6) / (13 : Rat))) = q11EdgeS003G012082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanH0) + ((q11EdgeS003G012082F03AtanDown * q11EdgeS003G012082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G012082F03AtanUp - q11EdgeS003G012082F03AtanDown)) = q11EdgeS003G012082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f94728d0167a589b : q11EdgeS003G012082F03AtanShifted.lo = N3.frac (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6b4f0fdd0e12a39 : q11EdgeS003G012082F03AtanShifted.hi = N3.frac (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanShifted_exact : atanS q11EdgeS003G012082F03AtanReduced = q11EdgeS003G012082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082F03AtanReduced q11EdgeS003G012082F03AtanRatio q11EdgeS003G012082F03AtanIndex q11EdgeS003G012082F03AtanSeries q11EdgeS003G012082F03AtanShifted
    q11EdgeS003G012082F03AtanIndex_exact q11EdgeS003G012082F03AtanRatio_exact q11EdgeS003G012082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F03AtanSeries.lo = N3.frac (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5102e7f42d7d56c6
  have hBridge5 : q11EdgeS003G012082F03AtanSeries.hi = N3.frac (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_840f49ad708a2b87
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G012082F03AtanSeries.lo) = N3.frac (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G012082F03AtanSeries.hi) = N3.frac (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G012082F03AtanShifted.lo = N3.frac (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f94728d0167a589b
  have hBridge17 : q11EdgeS003G012082F03AtanShifted.hi = N3.frac (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6b4f0fdd0e12a39
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G012082F03AtanSeries.lo) = q11EdgeS003G012082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G012082F03AtanSeries.hi) = q11EdgeS003G012082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G012082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_102475bc4552c698 : q11EdgeS003G012082F03AtanPositive.lo = N3.frac (346515120630757670225342679133027781453429819514242229655193863407338170499390801739058264113494844534180192148928439658629252059481029205949601284382829956009420881903057639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a90048e5323e19b : q11EdgeS003G012082F03AtanPositive.hi = N3.frac (346515120630963985498929099586342531307254740794973742362095831678721992991866734162313136227129130418338183503140821479739519157403652290066793605046823164790785752357307673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F03AtanPositive_exact : atanP q11EdgeS003G012082F03AtanMagnitude = q11EdgeS003G012082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082F03AtanMagnitude q11EdgeS003G012082F03AtanReduced q11EdgeS003G012082F03AtanShifted q11EdgeS003G012082F03AtanPositive
    q11EdgeS003G012082F03AtanReduced_exact q11EdgeS003G012082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F03AtanMagnitude = N3.frac (29743795000377680614221) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (1 : Int) * 1287564213350000000000 < (29743795000377680614221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28456230787027680614220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082F03AtanShifted.lo = N3.frac (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f94728d0167a589b
  have hBridge24 : q11EdgeS003G012082F03AtanShifted.hi = N3.frac (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6b4f0fdd0e12a39
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (514520222137358435322888784218457707406139403498992237825879082630168684264907010772278690304368479095984033783433550767428292569961048023724347878463441471757 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (346515120630757670225342679133027781453429819514242229655193863407338170499390801739058264113494844534180192148928439658629252059481029205949601284382829956009420881903057639 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082F03AtanShifted.hi) = N3.frac (346515120630757670225342679133027781453429819514242229655193863407338170499390801739058264113494844534180192148928439658629252059481029205949601284382829956009420881903057639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (514520222126541573166547373286590756925954086327818473162853651810931914680264384655128419059241426884153209558933276827293150243824129803907464357882619754227 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (346515120630963985498929099586342531307254740794973742362095831678721992991866734162313136227129130418338183503140821479739519157403652290066793605046823164790785752357307673 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082F03AtanShifted.lo) = N3.frac (346515120630963985498929099586342531307254740794973742362095831678721992991866734162313136227129130418338183503140821479739519157403652290066793605046823164790785752357307673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082F03AtanPositive.lo = N3.frac (346515120630757670225342679133027781453429819514242229655193863407338170499390801739058264113494844534180192148928439658629252059481029205949601284382829956009420881903057639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_102475bc4552c698
  have hBridge46 : q11EdgeS003G012082F03AtanPositive.hi = N3.frac (346515120630963985498929099586342531307254740794973742362095831678721992991866734162313136227129130418338183503140821479739519157403652290066793605046823164790785752357307673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a90048e5323e19b
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (346515120630757670225342679133027781453429819514242229655193863407338170499390801739058264113494844534180192148928439658629252059481029205949601284382829956009420881903057639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (346515120630757670225342679133027781453429819514242229655193863407338170499390801739058264113494844534180192148928439658629252059481029205949601284382829956009420881903057639 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082F03AtanShifted.hi) = q11EdgeS003G012082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (346515120630963985498929099586342531307254740794973742362095831678721992991866734162313136227129130418338183503140821479739519157403652290066793605046823164790785752357307673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (346515120630963985498929099586342531307254740794973742362095831678721992991866734162313136227129130418338183503140821479739519157403652290066793605046823164790785752357307673 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082F03AtanShifted.lo) = q11EdgeS003G012082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082F03AtanValue_exact : atanI q11EdgeS003G012082F03AtanArgument = q11EdgeS003G012082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082F03AtanArgument q11EdgeS003G012082F03AtanMagnitude q11EdgeS003G012082F03AtanPositive q11EdgeS003G012082F03AtanValue
    q11EdgeS003G012082F03AtanMagnitude_exact q11EdgeS003G012082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F03AtanArgument = N3.frac (29743795000377680614221) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (0 : Int) * 1287564213350000000000 ≤ (29743795000377680614221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29743795000377680614221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082F03AtanPositive.lo = N3.frac (346515120630757670225342679133027781453429819514242229655193863407338170499390801739058264113494844534180192148928439658629252059481029205949601284382829956009420881903057639) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_102475bc4552c698
  have hBridge10 : q11EdgeS003G012082F03AtanPositive.hi = N3.frac (346515120630963985498929099586342531307254740794973742362095831678721992991866734162313136227129130418338183503140821479739519157403652290066793605046823164790785752357307673) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a90048e5323e19b
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1679542315870 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (346515120630757670225342679133027781453429819514242229655193863407338170499390801739058264113494844534180192148928439658629252059481029205949601284382829956009420881903057639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44935363022196292677623722643661512839658048053194458426823177046068051433638993739227767485277015254928440832628433978818887215835281199681199917272411052316365288441380864 rfl
  have hInt13 : (346515120630757670225342679133027781453429819514242229655193863407338170499390801739058264113494844534180192148928439658629252059481029205949601284382829956009420881903057639 : Int) * 1099511627776 < ((1679542315870 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 181910606105006338914290323346491108408955245737589931484368914762994020657204952914182849912908142835628006377411478942119868662794576538914467044671345747683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS003G012082F03AtanPositive.lo) = N3.frac (1679542315870) 1099511627776 := root129_rdn_cert (1679542315870 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1679542315872 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (346515120630963985498929099586342531307254740794973742362095831678721992991866734162313136227129130418338183503140821479739519157403652290066793605046823164790785752357307673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44935436191049591118950103302806148683212954647021192643162674012259950539135680870560465740984302192962524165569537480919026650612923901199667094736560260452188709084725247 rfl
  have hInt17 : (346515120630963985498929099586342531307254740794973742362095831678721992991866734162313136227129130418338183503140821479739519157403652290066793605046823164790785752357307673 : Int) * 1099511627776 ≤ (1679542315872 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 181910532936153040472963942687346472565400339143763197268029417796802121551708265782850151657200855897593923044470375440019729228016933837395999867207196539547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS003G012082F03AtanPositive.hi) = N3.frac (1679542315872) 1099511627776 := root129_rup_cert (1679542315872 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082F03AtanValue.lo = N3.frac (839771157935) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G012082F03AtanValue.hi = N3.frac (52485697371) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1679542315870 : Int) * 549755813888 = (839771157935 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082F03AtanPositive.lo) = q11EdgeS003G012082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1679542315872 : Int) * 34359738368 = (52485697371 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082F03AtanPositive.hi) = q11EdgeS003G012082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082F03 : EV := ⟨⟨((2705301670825 : Rat) / 549755813888), ((5410603341657 : Rat) / 1099511627776)⟩, ⟨((243480355617 : Rat) / 137438953472), ((1947842844937 : Rat) / 1099511627776)⟩, ⟨((839771157935 : Rat) / 549755813888), ((52485697371 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G012082F03AtU_exact : edge q11EdgeS003G012082F03U q11EdgeS003G012082Y = q11EdgeS003G012082F03 := by
  refine q11Edge082_exact q11EdgeS003G012082F03U q11EdgeS003G012082Y q11EdgeS003G012082F03LogArgument q11EdgeS003G012082F03AtanArgument q11EdgeS003G012082F03LogValue q11EdgeS003G012082F03AtanValue q11EdgeS003G012082F03
    q11EdgeS003G012082F03LogArgument_exact q11EdgeS003G012082F03AtanArgument_exact q11EdgeS003G012082F03LogValue_exact q11EdgeS003G012082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F03U = N3.frac (29743795000377680614221) (5063226162868732645000) := rfl
  have hBridge5 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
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
  have hInt17 : 0 < (5063226162868732645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5063226162868732644999 rfl
  have hInt18 : (0 : Int) * 5063226162868732645000 ≤ (29743795000377680614221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29743795000377680614221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082F03LogValue.lo = N3.frac (243480355617) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G012082F03LogValue.hi = N3.frac (1947842844937) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (243480355617 : Int) * (137438953472 : Int) = (243480355617 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.lo) = N3.frac (243480355617) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1947842844937 : Int) * (1099511627776 : Int) = (1947842844937 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.hi) = N3.frac (1947842844937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082F03AtanValue.lo = N3.frac (839771157935) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G012082F03AtanValue.hi = N3.frac (52485697371) (34359738368) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((243480355617 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (106041402145 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.lo) - (1 : Rat)) = N3.frac (106041402145) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (139176901003345768007952498688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29743795000377680614221 : Int) * (106041402145 : Int) * (139176901003345768007952498688000 : Int) = (630814745390698011378995933380809 : Int) * 5063226162868732645000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.lo) - (1 : Rat))) = N3.frac (630814745390698011378995933380809) (139176901003345768007952498688000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (839771157935 : Int) * (4349278156354555250248515584 : Int) = (1689467641188432633487890625 : Int) * 1012645232573746529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082F03AtanValue.lo) = N3.frac (1689467641188432633487890625) (4349278156354555250248515584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (139176901003345768007952498688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (139176901003345768007952498688000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((630814745390698011378995933380809 : Int) * 4349278156354555250248515584 + (1689467641188432633487890625 : Int) * 139176901003345768007952498688000) * (139176901003345768007952498688000 : Int) = (684877709908727855650608433380809 : Int) * 139176901003345768007952498688000 * 4349278156354555250248515584 := rfl
  have hBridge57 : ((q11EdgeS003G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F03AtanValue.lo)) = N3.frac (684877709908727855650608433380809) (139176901003345768007952498688000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1947842844937 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (848331217161 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.hi) - (1 : Rat)) = N3.frac (848331217161) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29743795000377680614221 : Int) * (848331217161 : Int) * (5567076040133830720318099947520000 : Int) = (25232589815657664250160215015846581 : Int) * 5063226162868732645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.hi) - (1 : Rat))) = N3.frac (25232589815657664250160215015846581) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (271829884772159703140532224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (52485697371 : Int) * (271829884772159703140532224 : Int) = (105591727574402778285703125 : Int) * 1012645232573746529 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082F03AtanValue.hi) = N3.frac (105591727574402778285703125) (271829884772159703140532224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (271829884772159703140532224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25232589815657664250160215015846581 : Int) * 271829884772159703140532224 + (105591727574402778285703125 : Int) * 5567076040133830720318099947520000) * (5567076040133830720318099947520000 : Int) = (27395108396381433149451415015846581 : Int) * 5567076040133830720318099947520000 * 271829884772159703140532224 := rfl
  have hBridge77 : ((q11EdgeS003G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F03AtanValue.hi)) = N3.frac (27395108396381433149451415015846581) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (139176901003345768007952498688000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5410603341650 : Int) * 139176901003345768007952498688000 ≤ (684877709908727855650608433380809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50638741580984935566517714550784 rfl
  have hInt80 : (684877709908727855650608433380809 : Int) * 1099511627776 < ((5410603341650 : Int)+1) * 139176901003345768007952498688000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88538159422360832441434784137215 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F03AtanValue.lo))) = N3.frac (5410603341650) 1099511627776 := root129_rdn_cert (5410603341650 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5567076040133830720318099947520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5410603341657 : Int)-1) * 5567076040133830720318099947520000 < (27395108396381433149451415015846581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4158125527710494147692880101113855 rfl
  have hInt84 : (27395108396381433149451415015846581 : Int) * 1099511627776 ≤ (5410603341657 : Int) * 5567076040133830720318099947520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1408950512423336572625219846406144 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F03AtanValue.hi))) = N3.frac (5410603341657) 1099511627776 := root129_rup_cert (5410603341657 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082F03.g.lo = N3.frac (2705301670825) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5410603341650 : Int) * 549755813888 = (2705301670825 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F03AtanValue.lo))) = q11EdgeS003G012082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082F03.g.hi = N3.frac (5410603341657) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5410603341657 : Int) * 1099511627776 = (5410603341657 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F03AtanValue.hi))) = q11EdgeS003G012082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082F03.l.lo = N3.frac (243480355617) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (243480355617 : Int) * 137438953472 = (243480355617 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.lo) = q11EdgeS003G012082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082F03.l.hi = N3.frac (1947842844937) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1947842844937 : Int) * 1099511627776 = (1947842844937 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F03LogValue.hi) = q11EdgeS003G012082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082F03.a.lo = N3.frac (839771157935) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (839771157935 : Int) * 549755813888 = (839771157935 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G012082F03AtanValue.lo = q11EdgeS003G012082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082F03.a.hi = N3.frac (52485697371) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (52485697371 : Int) * 34359738368 = (52485697371 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G012082F03AtanValue.hi = q11EdgeS003G012082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082F03_exact : edge (q11EdgeS003G012082X + frequencyEdge 3) q11EdgeS003G012082Y = q11EdgeS003G012082F03 := by
  rw [q11EdgeS003G012082F03U_exact]
  exact q11EdgeS003G012082F03AtU_exact

end Li2Lean.P0.Q11Data
end
