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
def q11EdgeS003G012082F00U : Rat := ((14554116511771482679221 : Rat) / 5063226162868732645000)
def q11EdgeS003G012082F00LogArgument : Rat := ((213480129041718915039019430960200012385166841 : Rat) / 25636259176358429956649613388488696025000000)
def q11EdgeS003G012082F00AtanArgument : Rat := ((14554116511771482679221 : Rat) / 1287564213350000000000)
theorem q11EdgeS003G012082F00U_exact : q11EdgeS003G012082X + frequencyEdge 0 = q11EdgeS003G012082F00U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 2 + (1 : Int) * 5063226162868732645000) * (5063226162868732645000 : Int) = (14554116511771482679221 : Int) * 5063226162868732645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G012082X + frequencyEdge 0) = N3.frac (14554116511771482679221) (5063226162868732645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082F00U = N3.frac (14554116511771482679221) (5063226162868732645000) := rfl
  have hInt9 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14554116511771482679221 : Int) * 5063226162868732645000 = (14554116511771482679221 : Int) * 5063226162868732645000 := rfl
  have hBridge12 : (q11EdgeS003G012082X + frequencyEdge 0) = q11EdgeS003G012082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082F00LogArgument_exact : q11EdgeS003G012082F00U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082F00LogArgument := by
  have hBridge1 : q11EdgeS003G012082F00U = N3.frac (14554116511771482679221) (5063226162868732645000) := rfl
  have hInt2 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14554116511771482679221 : Int) * (14554116511771482679221 : Int) * (25636259176358429956649613388488696025000000 : Int) = (211822307438219310720796930960200012385166841 : Int) * 5063226162868732645000 * 5063226162868732645000 := rfl
  have hBridge6 : (q11EdgeS003G012082F00U * q11EdgeS003G012082F00U) = N3.frac (211822307438219310720796930960200012385166841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00U ^ 2) = (q11EdgeS003G012082F00U * q11EdgeS003G012082F00U) := pow_two q11EdgeS003G012082F00U
  have hBridge8 : (q11EdgeS003G012082F00U ^ 2) = N3.frac (211822307438219310720796930960200012385166841) (25636259176358429956649613388488696025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211822307438219310720796930960200012385166841 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 25636259176358429956649613388488696025000000) * (25636259176358429956649613388488696025000000 : Int) = (213480129041718915039019430960200012385166841 : Int) * 25636259176358429956649613388488696025000000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082F00U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (213480129041718915039019430960200012385166841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082F00LogArgument = N3.frac (213480129041718915039019430960200012385166841) (25636259176358429956649613388488696025000000) := rfl
  have hInt23 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213480129041718915039019430960200012385166841 : Int) * 25636259176358429956649613388488696025000000 = (213480129041718915039019430960200012385166841 : Int) * 25636259176358429956649613388488696025000000 := rfl
  have hBridge26 : ((q11EdgeS003G012082F00U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082F00AtanArgument_exact : q11EdgeS003G012082F00U / q11EdgeS003G012082Y = q11EdgeS003G012082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G012082F00U = N3.frac (14554116511771482679221) (5063226162868732645000) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14554116511771482679221 : Int) * 1012645232573746529 * (1287564213350000000000 : Int) = (14554116511771482679221 : Int) * 5063226162868732645000 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082F00U / q11EdgeS003G012082Y) = N3.frac (14554116511771482679221) (1287564213350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082F00AtanArgument = N3.frac (14554116511771482679221) (1287564213350000000000) := rfl
  have hInt10 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14554116511771482679221 : Int) * 1287564213350000000000 = (14554116511771482679221 : Int) * 1287564213350000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082F00U / q11EdgeS003G012082Y) = q11EdgeS003G012082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082F00LogK : Int := 3
def q11EdgeS003G012082F00LogDown : Rat := ((143061460921 : Rat) / 137438953472)
def q11EdgeS003G012082F00LogUp : Rat := ((1144491687369 : Rat) / 1099511627776)
def q11EdgeS003G012082F00LogY : Rat := ((5622507449 : Rat) / 280500414393)
theorem q11EdgeS003G012082F00LogK_exact : logRed q11EdgeS003G012082F00LogArgument = q11EdgeS003G012082F00LogK := by
  have hBridge1 : q11EdgeS003G012082F00LogArgument = N3.frac (213480129041718915039019430960200012385166841) (25636259176358429956649613388488696025000000) := rfl
  have hInt2 : (25636259176358429956649613388488696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7455737259186292717920452650943989115125239 : Int) * 213480129041718915039019430960200012385166841 + (62085959626280071194473953503451473457472065 : Int) * 25636259176358429956649613388488696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082F00LogArgument.num = (213480129041718915039019430960200012385166841 : Int) ∧ q11EdgeS003G012082F00LogArgument.den = (25636259176358429956649613388488696025000000 : Nat) := N3.canonical hInt2 (-7455737259186292717920452650943989115125239) (62085959626280071194473953503451473457472065) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 213480129041718915039019430960200012385166841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (213480129041718915039019430960200012385166841 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 213480129041718915039019430960200012385166841 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25636259176358429956649613388488696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25636259176358429956649613388488696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25636259176358429956649613388488696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (205090073410867439653196907107909568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213480129041718915039019430960200012385166841 : Int) * 1 * (205090073410867439653196907107909568200000000 : Int) = (213480129041718915039019430960200012385166841 : Int) * 25636259176358429956649613388488696025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082F00LogArgument / pow2z (3 : Int)) = N3.frac (213480129041718915039019430960200012385166841) (205090073410867439653196907107909568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (205090073410867439653196907107909568200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205090073410867439653196907107909568199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (213480129041718915039019430960200012385166841 : Int) * 3 ≤ (4 : Int) * 205090073410867439653196907107909568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179919906518313013495729335551038235644499477 rfl
  have hBridge42 : (q11EdgeS003G012082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (205090073410867439653196907107909568200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205090073410867439653196907107909568199999999 rfl
  have hInt45 : (2 : Int) * 205090073410867439653196907107909568200000000 ≤ (213480129041718915039019430960200012385166841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230260240303421865810664478664780900755500523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G012082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G012082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 213480129041718915039019430960200012385166841 : Int) - (Nat.log2 25636259176358429956649613388488696025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G012082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G012082F00LogDown_exact : rdn (q11EdgeS003G012082F00LogArgument / pow2z q11EdgeS003G012082F00LogK) = q11EdgeS003G012082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G012082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G012082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F00LogArgument = N3.frac (213480129041718915039019430960200012385166841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205090073410867439653196907107909568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213480129041718915039019430960200012385166841 : Int) * 1 * (205090073410867439653196907107909568200000000 : Int) = (213480129041718915039019430960200012385166841 : Int) * 25636259176358429956649613388488696025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F00LogArgument / pow2z q11EdgeS003G012082F00LogK) = N3.frac (213480129041718915039019430960200012385166841) (205090073410867439653196907107909568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205090073410867439653196907107909568200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1144491687368 : Int) * 205090073410867439653196907107909568200000000 ≤ (213480129041718915039019430960200012385166841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60228130343660138452591719779879127649775616 rfl
  have hInt18 : (213480129041718915039019430960200012385166841 : Int) * 1099511627776 < ((1144491687368 : Int)+1) * 205090073410867439653196907107909568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144861943067207301200605187328030440550224383 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082F00LogArgument / pow2z q11EdgeS003G012082F00LogK)) = N3.frac (1144491687368) 1099511627776 := root129_rdn_cert (1144491687368 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082F00LogDown = N3.frac (143061460921) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1144491687368 : Int) * 137438953472 = (143061460921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082F00LogArgument / pow2z q11EdgeS003G012082F00LogK)) = q11EdgeS003G012082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082F00LogUp_exact : rup (q11EdgeS003G012082F00LogArgument / pow2z q11EdgeS003G012082F00LogK) = q11EdgeS003G012082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G012082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G012082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F00LogArgument = N3.frac (213480129041718915039019430960200012385166841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205090073410867439653196907107909568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (213480129041718915039019430960200012385166841 : Int) * 1 * (205090073410867439653196907107909568200000000 : Int) = (213480129041718915039019430960200012385166841 : Int) * 25636259176358429956649613388488696025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F00LogArgument / pow2z q11EdgeS003G012082F00LogK) = N3.frac (213480129041718915039019430960200012385166841) (205090073410867439653196907107909568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205090073410867439653196907107909568200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1144491687369 : Int)-1) * 205090073410867439653196907107909568200000000 < (213480129041718915039019430960200012385166841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60228130343660138452591719779879127649775615 rfl
  have hInt18 : (213480129041718915039019430960200012385166841 : Int) * 1099511627776 ≤ (1144491687369 : Int) * 205090073410867439653196907107909568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144861943067207301200605187328030440550224384 rfl
  have hBridge19 : (rup (q11EdgeS003G012082F00LogArgument / pow2z q11EdgeS003G012082F00LogK)) = N3.frac (1144491687369) 1099511627776 := root129_rup_cert (1144491687369 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082F00LogUp = N3.frac (1144491687369) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1144491687369 : Int) * 1099511627776 = (1144491687369 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082F00LogArgument / pow2z q11EdgeS003G012082F00LogK)) = q11EdgeS003G012082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082F00LogY_exact : logCoordinate q11EdgeS003G012082F00LogDown = q11EdgeS003G012082F00LogY := by
  have hBridge1 : q11EdgeS003G012082F00LogDown = N3.frac (143061460921) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((143061460921 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (5622507449 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082F00LogDown - (1 : Rat)) = N3.frac (5622507449) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((143061460921 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (280500414393 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082F00LogDown + (1 : Rat)) = N3.frac (280500414393) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5622507449 : Int) * 137438953472 * (280500414393 : Int) = (5622507449 : Int) * 137438953472 * (280500414393 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082F00LogDown - (1 : Rat)) / (q11EdgeS003G012082F00LogDown + (1 : Rat))) = N3.frac (5622507449) (280500414393) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082F00LogDown = ((q11EdgeS003G012082F00LogDown - (1 : Rat)) / (q11EdgeS003G012082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082F00LogDown = N3.frac (5622507449) (280500414393) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt23 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5622507449 : Int) * 280500414393 = (5622507449 : Int) * 280500414393 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082F00LogDown = q11EdgeS003G012082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082F00LogH0 : Rat := ((129006462439236605959101435225236174264690104370383780377456198486265059487531543254830378783450186991198337936498412 : Rat) / 128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985)
def q11EdgeS003G012082F00LogH1 : Rat := ((546600136682012301232220469818396136442725705342394639548543078738335689455888703942531314227 : Rat) / 1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265)
def q11EdgeS003G012082F00LogH2 : Rat := ((4168443483430294206370299330599415127256499467569627765258147567890272 : Rat) / 20836235780453304559833423187239779231786799034948495494049042112582985)
def q11EdgeS003G012082F00LogH3 : Rat := ((7568676524771921512612641308757712404781888735 : Rat) / 52964178980900154208580900998476192207099221253)
def q11EdgeS003G012082F00LogH4 : Rat := ((10688516302854549154708 : Rat) / 96165034135676881904771)
def q11EdgeS003G012082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082F00LogP1 : Rat := ((31612590014060487601 : Rat) / 78680482474644721558449)
def q11EdgeS003G012082F00LogP2 : Rat := ((999355847397076859658690491577874735201 : Rat) / 6190618322442875167236728688133580907323285601)
def q11EdgeS003G012082F00LogP3 : Rat := ((31592226681917788464191169756024841823995083230224818742801 : Rat) / 487080836426181145554547555026384449574236860557237557003743841592849)
def q11EdgeS003G012082F00LogP4 : Rat := ((998712109726729571974291566719714129245082211687241894784022556965625868510401 : Rat) / 38323755214165437933505151869960500300327573234641832520945966577149355192707753793813931201)
def q11EdgeS003G012082F00LogP5 : Rat := ((31571876466868493235480002484192531349653198230876976178284565595604470409732716255985349600038001 : Rat) / 3015331550490718007050981609998537494498966722688887118892576823391623144127583713449762017223476181213435986267249)
def q11EdgeS003G012082F00LogP6 : Rat := ((998068786721678238173710908166778922831171483400041777739117734413092425236680204883018149553998460121574622189325601 : Rat) / 237247741213628233509923782234201128735751318849696334702463914352629061710537631497385471589846645027132683714282347209658346137487936801)
theorem q11EdgeS003G012082F00LogH6_exact : hsum (q11EdgeS003G012082F00LogY ^ 2) 6 0 = q11EdgeS003G012082F00LogH6 := by
  have hBridge1 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt2 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge6 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge8 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082F00LogH5_exact : hsum (q11EdgeS003G012082F00LogY ^ 2) 5 1 = q11EdgeS003G012082F00LogH5 := by
  have hBridge1 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt2 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge6 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge8 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31612590014060487601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 78680482474644721558449 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH6)) = q11EdgeS003G012082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F00LogY ^ 2) 5 0 q11EdgeS003G012082F00LogH6 q11EdgeS003G012082F00LogH5 q11EdgeS003G012082F00LogH6_exact hBridge32
theorem q11EdgeS003G012082F00LogH4_exact : hsum (q11EdgeS003G012082F00LogY ^ 2) 4 2 = q11EdgeS003G012082F00LogH4 := by
  have hBridge1 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt2 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge6 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge8 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F00LogH4 = N3.frac (10688516302854549154708) (96165034135676881904771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (865485307221091937142939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31612590014060487601 : Int) * (1 : Int) * (865485307221091937142939 : Int) = (31612590014060487601 : Int) * 78680482474644721558449 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH5) = N3.frac (31612590014060487601) (865485307221091937142939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (865485307221091937142939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96165034135676881904771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 865485307221091937142939 + (31612590014060487601 : Int) * 9) * (96165034135676881904771 : Int) = (10688516302854549154708 : Int) * 9 * 865485307221091937142939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH5)) = N3.frac (10688516302854549154708) (96165034135676881904771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96165034135676881904771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96165034135676881904771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10688516302854549154708 : Int) * 96165034135676881904771 = (10688516302854549154708 : Int) * 96165034135676881904771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH5)) = q11EdgeS003G012082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F00LogY ^ 2) 4 1 q11EdgeS003G012082F00LogH5 q11EdgeS003G012082F00LogH4 q11EdgeS003G012082F00LogH5_exact hBridge32
theorem q11EdgeS003G012082F00LogH3_exact : hsum (q11EdgeS003G012082F00LogY ^ 2) 3 3 = q11EdgeS003G012082F00LogH3 := by
  have hBridge1 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt2 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge6 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge8 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F00LogH3 = N3.frac (7568676524771921512612641308757712404781888735) (52964178980900154208580900998476192207099221253) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F00LogH4 = N3.frac (10688516302854549154708) (96165034135676881904771) := rfl
  have hInt19 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96165034135676881904771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7566311282985736315511557285496598886728460179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31612590014060487601 : Int) * (10688516302854549154708 : Int) * (7566311282985736315511557285496598886728460179 : Int) = (337891683740742443012003323016216864775508 : Int) * 78680482474644721558449 * 96165034135676881904771 := rfl
  have hBridge23 : ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH4) = N3.frac (337891683740742443012003323016216864775508) (7566311282985736315511557285496598886728460179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7566311282985736315511557285496598886728460179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52964178980900154208580900998476192207099221253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7566311282985736315511557285496598886728460179 + (337891683740742443012003323016216864775508 : Int) * 7) * (52964178980900154208580900998476192207099221253 : Int) = (7568676524771921512612641308757712404781888735 : Int) * 7 * 7566311282985736315511557285496598886728460179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH4)) = N3.frac (7568676524771921512612641308757712404781888735) (52964178980900154208580900998476192207099221253) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52964178980900154208580900998476192207099221253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52964178980900154208580900998476192207099221253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7568676524771921512612641308757712404781888735 : Int) * 52964178980900154208580900998476192207099221253 = (7568676524771921512612641308757712404781888735 : Int) * 52964178980900154208580900998476192207099221253 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH4)) = q11EdgeS003G012082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F00LogY ^ 2) 3 2 q11EdgeS003G012082F00LogH4 q11EdgeS003G012082F00LogH3 q11EdgeS003G012082F00LogH4_exact hBridge32
theorem q11EdgeS003G012082F00LogH2_exact : hsum (q11EdgeS003G012082F00LogY ^ 2) 2 4 = q11EdgeS003G012082F00LogH2 := by
  have hBridge1 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt2 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge6 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge8 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F00LogH2 = N3.frac (4168443483430294206370299330599415127256499467569627765258147567890272) (20836235780453304559833423187239779231786799034948495494049042112582985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F00LogH3 = N3.frac (7568676524771921512612641308757712404781888735) (52964178980900154208580900998476192207099221253) := rfl
  have hInt19 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52964178980900154208580900998476192207099221253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4167247156090660911966684637447955846357359806989699098809808422516597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31612590014060487601 : Int) * (7568676524771921512612641308757712404781888735 : Int) * (4167247156090660911966684637447955846357359806989699098809808422516597 : Int) = (239265467926658880722938630291856179827932115985733289667829074735 : Int) * 78680482474644721558449 * 52964178980900154208580900998476192207099221253 := rfl
  have hBridge23 : ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH3) = N3.frac (239265467926658880722938630291856179827932115985733289667829074735) (4167247156090660911966684637447955846357359806989699098809808422516597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4167247156090660911966684637447955846357359806989699098809808422516597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20836235780453304559833423187239779231786799034948495494049042112582985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4167247156090660911966684637447955846357359806989699098809808422516597 + (239265467926658880722938630291856179827932115985733289667829074735 : Int) * 5) * (20836235780453304559833423187239779231786799034948495494049042112582985 : Int) = (4168443483430294206370299330599415127256499467569627765258147567890272 : Int) * 5 * 4167247156090660911966684637447955846357359806989699098809808422516597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH3)) = N3.frac (4168443483430294206370299330599415127256499467569627765258147567890272) (20836235780453304559833423187239779231786799034948495494049042112582985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20836235780453304559833423187239779231786799034948495494049042112582985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20836235780453304559833423187239779231786799034948495494049042112582985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4168443483430294206370299330599415127256499467569627765258147567890272 : Int) * 20836235780453304559833423187239779231786799034948495494049042112582985 = (4168443483430294206370299330599415127256499467569627765258147567890272 : Int) * 20836235780453304559833423187239779231786799034948495494049042112582985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH3)) = q11EdgeS003G012082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F00LogY ^ 2) 2 3 q11EdgeS003G012082F00LogH3 q11EdgeS003G012082F00LogH2 q11EdgeS003G012082F00LogH3_exact hBridge32
theorem q11EdgeS003G012082F00LogH1_exact : hsum (q11EdgeS003G012082F00LogY ^ 2) 1 5 = q11EdgeS003G012082F00LogH1 := by
  have hBridge1 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt2 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge6 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge8 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F00LogH1 = N3.frac (546600136682012301232220469818396136442725705342394639548543078738335689455888703942531314227) (1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F00LogH2 = N3.frac (4168443483430294206370299330599415127256499467569627765258147567890272) (20836235780453304559833423187239779231786799034948495494049042112582985) := rfl
  have hInt19 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20836235780453304559833423187239779231786799034948495494049042112582985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31612590014060487601 : Int) * (4168443483430294206370299330599415127256499467569627765258147567890272 : Int) * (1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265 : Int) = (131775294838464032239600561551965493610309218798138786906147916020809856167029475184517472 : Int) * 78680482474644721558449 * 20836235780453304559833423187239779231786799034948495494049042112582985 := rfl
  have hBridge23 : ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH2) = N3.frac (131775294838464032239600561551965493610309218798138786906147916020809856167029475184517472) (1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265 + (131775294838464032239600561551965493610309218798138786906147916020809856167029475184517472 : Int) * 3) * (1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265 : Int) = (546600136682012301232220469818396136442725705342394639548543078738335689455888703942531314227 : Int) * 3 * 1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH2)) = N3.frac (546600136682012301232220469818396136442725705342394639548543078738335689455888703942531314227) (1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (546600136682012301232220469818396136442725705342394639548543078738335689455888703942531314227 : Int) * 1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265 = (546600136682012301232220469818396136442725705342394639548543078738335689455888703942531314227 : Int) * 1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH2)) = q11EdgeS003G012082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F00LogY ^ 2) 1 4 q11EdgeS003G012082F00LogH2 q11EdgeS003G012082F00LogH1 q11EdgeS003G012082F00LogH2_exact hBridge32
theorem q11EdgeS003G012082F00LogH0_exact : hsum (q11EdgeS003G012082F00LogY ^ 2) 0 6 = q11EdgeS003G012082F00LogH0 := by
  have hBridge1 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt2 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge6 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge8 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082F00LogH0 = N3.frac (129006462439236605959101435225236174264690104370383780377456198486265059487531543254830378783450186991198337936498412) (128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082F00LogH1 = N3.frac (546600136682012301232220469818396136442725705342394639548543078738335689455888703942531314227) (1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265) := rfl
  have hInt19 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31612590014060487601 : Int) * (546600136682012301232220469818396136442725705342394639548543078738335689455888703942531314227 : Int) * (128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985 : Int) = (17279446022557879698333019743181444456527899803609180384856596734513877629351068368336935557039239290242968399427 : Int) * 78680482474644721558449 * 1639405084161521511599942607770532512847346188370789502284910792466944638799165023402040390265 := rfl
  have hBridge23 : ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH1) = N3.frac (17279446022557879698333019743181444456527899803609180384856596734513877629351068368336935557039239290242968399427) (128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985 + (17279446022557879698333019743181444456527899803609180384856596734513877629351068368336935557039239290242968399427 : Int) * 1) * (128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985 : Int) = (129006462439236605959101435225236174264690104370383780377456198486265059487531543254830378783450186991198337936498412 : Int) * 1 * 128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH1)) = N3.frac (129006462439236605959101435225236174264690104370383780377456198486265059487531543254830378783450186991198337936498412) (128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129006462439236605959101435225236174264690104370383780377456198486265059487531543254830378783450186991198337936498412 : Int) * 128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985 = (129006462439236605959101435225236174264690104370383780377456198486265059487531543254830378783450186991198337936498412 : Int) * 128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082F00LogY ^ 2) * q11EdgeS003G012082F00LogH1)) = q11EdgeS003G012082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082F00LogY ^ 2) 0 5 q11EdgeS003G012082F00LogH1 q11EdgeS003G012082F00LogH0 q11EdgeS003G012082F00LogH1_exact hBridge32
theorem q11EdgeS003G012082F00LogP0_exact : (q11EdgeS003G012082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082F00LogP0 := by
  have hBridge1 : q11EdgeS003G012082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082F00LogP1_exact : (q11EdgeS003G012082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082F00LogP1 := by
  have hBridge1 : q11EdgeS003G012082F00LogP1 = N3.frac (31612590014060487601) (78680482474644721558449) := rfl
  have hBridge2 : q11EdgeS003G012082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt4 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge8 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge10 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31612590014060487601 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 1 * 78680482474644721558449 := rfl
  have hBridge15 : (q11EdgeS003G012082F00LogP0 * (q11EdgeS003G012082F00LogY ^ 2)) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31612590014060487601 : Int) * 78680482474644721558449 = (31612590014060487601 : Int) * 78680482474644721558449 := rfl
  have hBridge19 : (q11EdgeS003G012082F00LogP0 * (q11EdgeS003G012082F00LogY ^ 2)) = q11EdgeS003G012082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F00LogY ^ 2) 0 q11EdgeS003G012082F00LogP0 q11EdgeS003G012082F00LogP1 q11EdgeS003G012082F00LogP0_exact hBridge19
theorem q11EdgeS003G012082F00LogP2_exact : (q11EdgeS003G012082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082F00LogP2 := by
  have hBridge1 : q11EdgeS003G012082F00LogP2 = N3.frac (999355847397076859658690491577874735201) (6190618322442875167236728688133580907323285601) := rfl
  have hBridge2 : q11EdgeS003G012082F00LogP1 = N3.frac (31612590014060487601) (78680482474644721558449) := rfl
  have hBridge3 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt4 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge8 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge10 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge9.trans hBridge8
  have hInt11 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6190618322442875167236728688133580907323285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31612590014060487601 : Int) * (31612590014060487601 : Int) * (6190618322442875167236728688133580907323285601 : Int) = (999355847397076859658690491577874735201 : Int) * 78680482474644721558449 * 78680482474644721558449 := rfl
  have hBridge15 : (q11EdgeS003G012082F00LogP1 * (q11EdgeS003G012082F00LogY ^ 2)) = N3.frac (999355847397076859658690491577874735201) (6190618322442875167236728688133580907323285601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6190618322442875167236728688133580907323285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6190618322442875167236728688133580907323285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (999355847397076859658690491577874735201 : Int) * 6190618322442875167236728688133580907323285601 = (999355847397076859658690491577874735201 : Int) * 6190618322442875167236728688133580907323285601 := rfl
  have hBridge19 : (q11EdgeS003G012082F00LogP1 * (q11EdgeS003G012082F00LogY ^ 2)) = q11EdgeS003G012082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F00LogY ^ 2) 1 q11EdgeS003G012082F00LogP1 q11EdgeS003G012082F00LogP2 q11EdgeS003G012082F00LogP1_exact hBridge19
theorem q11EdgeS003G012082F00LogP3_exact : (q11EdgeS003G012082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082F00LogP3 := by
  have hBridge1 : q11EdgeS003G012082F00LogP3 = N3.frac (31592226681917788464191169756024841823995083230224818742801) (487080836426181145554547555026384449574236860557237557003743841592849) := rfl
  have hBridge2 : q11EdgeS003G012082F00LogP2 = N3.frac (999355847397076859658690491577874735201) (6190618322442875167236728688133580907323285601) := rfl
  have hBridge3 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt4 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge8 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge10 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge9.trans hBridge8
  have hInt11 : (6190618322442875167236728688133580907323285601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (487080836426181145554547555026384449574236860557237557003743841592849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (999355847397076859658690491577874735201 : Int) * (31612590014060487601 : Int) * (487080836426181145554547555026384449574236860557237557003743841592849 : Int) = (31592226681917788464191169756024841823995083230224818742801 : Int) * 6190618322442875167236728688133580907323285601 * 78680482474644721558449 := rfl
  have hBridge15 : (q11EdgeS003G012082F00LogP2 * (q11EdgeS003G012082F00LogY ^ 2)) = N3.frac (31592226681917788464191169756024841823995083230224818742801) (487080836426181145554547555026384449574236860557237557003743841592849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (487080836426181145554547555026384449574236860557237557003743841592849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (487080836426181145554547555026384449574236860557237557003743841592849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31592226681917788464191169756024841823995083230224818742801 : Int) * 487080836426181145554547555026384449574236860557237557003743841592849 = (31592226681917788464191169756024841823995083230224818742801 : Int) * 487080836426181145554547555026384449574236860557237557003743841592849 := rfl
  have hBridge19 : (q11EdgeS003G012082F00LogP2 * (q11EdgeS003G012082F00LogY ^ 2)) = q11EdgeS003G012082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F00LogY ^ 2) 2 q11EdgeS003G012082F00LogP2 q11EdgeS003G012082F00LogP3 q11EdgeS003G012082F00LogP2_exact hBridge19
theorem q11EdgeS003G012082F00LogP4_exact : (q11EdgeS003G012082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082F00LogP4 := by
  have hBridge1 : q11EdgeS003G012082F00LogP4 = N3.frac (998712109726729571974291566719714129245082211687241894784022556965625868510401) (38323755214165437933505151869960500300327573234641832520945966577149355192707753793813931201) := rfl
  have hBridge2 : q11EdgeS003G012082F00LogP3 = N3.frac (31592226681917788464191169756024841823995083230224818742801) (487080836426181145554547555026384449574236860557237557003743841592849) := rfl
  have hBridge3 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt4 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge8 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge10 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge9.trans hBridge8
  have hInt11 : (487080836426181145554547555026384449574236860557237557003743841592849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38323755214165437933505151869960500300327573234641832520945966577149355192707753793813931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31592226681917788464191169756024841823995083230224818742801 : Int) * (31612590014060487601 : Int) * (38323755214165437933505151869960500300327573234641832520945966577149355192707753793813931201 : Int) = (998712109726729571974291566719714129245082211687241894784022556965625868510401 : Int) * 487080836426181145554547555026384449574236860557237557003743841592849 * 78680482474644721558449 := rfl
  have hBridge15 : (q11EdgeS003G012082F00LogP3 * (q11EdgeS003G012082F00LogY ^ 2)) = N3.frac (998712109726729571974291566719714129245082211687241894784022556965625868510401) (38323755214165437933505151869960500300327573234641832520945966577149355192707753793813931201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38323755214165437933505151869960500300327573234641832520945966577149355192707753793813931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38323755214165437933505151869960500300327573234641832520945966577149355192707753793813931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (998712109726729571974291566719714129245082211687241894784022556965625868510401 : Int) * 38323755214165437933505151869960500300327573234641832520945966577149355192707753793813931201 = (998712109726729571974291566719714129245082211687241894784022556965625868510401 : Int) * 38323755214165437933505151869960500300327573234641832520945966577149355192707753793813931201 := rfl
  have hBridge19 : (q11EdgeS003G012082F00LogP3 * (q11EdgeS003G012082F00LogY ^ 2)) = q11EdgeS003G012082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F00LogY ^ 2) 3 q11EdgeS003G012082F00LogP3 q11EdgeS003G012082F00LogP4 q11EdgeS003G012082F00LogP3_exact hBridge19
theorem q11EdgeS003G012082F00LogP5_exact : (q11EdgeS003G012082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082F00LogP5 := by
  have hBridge1 : q11EdgeS003G012082F00LogP5 = N3.frac (31571876466868493235480002484192531349653198230876976178284565595604470409732716255985349600038001) (3015331550490718007050981609998537494498966722688887118892576823391623144127583713449762017223476181213435986267249) := rfl
  have hBridge2 : q11EdgeS003G012082F00LogP4 = N3.frac (998712109726729571974291566719714129245082211687241894784022556965625868510401) (38323755214165437933505151869960500300327573234641832520945966577149355192707753793813931201) := rfl
  have hBridge3 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt4 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge8 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge10 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge9.trans hBridge8
  have hInt11 : (38323755214165437933505151869960500300327573234641832520945966577149355192707753793813931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3015331550490718007050981609998537494498966722688887118892576823391623144127583713449762017223476181213435986267249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (998712109726729571974291566719714129245082211687241894784022556965625868510401 : Int) * (31612590014060487601 : Int) * (3015331550490718007050981609998537494498966722688887118892576823391623144127583713449762017223476181213435986267249 : Int) = (31571876466868493235480002484192531349653198230876976178284565595604470409732716255985349600038001 : Int) * 38323755214165437933505151869960500300327573234641832520945966577149355192707753793813931201 * 78680482474644721558449 := rfl
  have hBridge15 : (q11EdgeS003G012082F00LogP4 * (q11EdgeS003G012082F00LogY ^ 2)) = N3.frac (31571876466868493235480002484192531349653198230876976178284565595604470409732716255985349600038001) (3015331550490718007050981609998537494498966722688887118892576823391623144127583713449762017223476181213435986267249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3015331550490718007050981609998537494498966722688887118892576823391623144127583713449762017223476181213435986267249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3015331550490718007050981609998537494498966722688887118892576823391623144127583713449762017223476181213435986267249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31571876466868493235480002484192531349653198230876976178284565595604470409732716255985349600038001 : Int) * 3015331550490718007050981609998537494498966722688887118892576823391623144127583713449762017223476181213435986267249 = (31571876466868493235480002484192531349653198230876976178284565595604470409732716255985349600038001 : Int) * 3015331550490718007050981609998537494498966722688887118892576823391623144127583713449762017223476181213435986267249 := rfl
  have hBridge19 : (q11EdgeS003G012082F00LogP4 * (q11EdgeS003G012082F00LogY ^ 2)) = q11EdgeS003G012082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F00LogY ^ 2) 4 q11EdgeS003G012082F00LogP4 q11EdgeS003G012082F00LogP5 q11EdgeS003G012082F00LogP4_exact hBridge19
theorem q11EdgeS003G012082F00LogP6_exact : (q11EdgeS003G012082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082F00LogP6 := by
  have hBridge1 : q11EdgeS003G012082F00LogP6 = N3.frac (998068786721678238173710908166778922831171483400041777739117734413092425236680204883018149553998460121574622189325601) (237247741213628233509923782234201128735751318849696334702463914352629061710537631497385471589846645027132683714282347209658346137487936801) := rfl
  have hBridge2 : q11EdgeS003G012082F00LogP5 = N3.frac (31571876466868493235480002484192531349653198230876976178284565595604470409732716255985349600038001) (3015331550490718007050981609998537494498966722688887118892576823391623144127583713449762017223476181213435986267249) := rfl
  have hBridge3 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hInt4 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge8 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge10 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge9.trans hBridge8
  have hInt11 : (3015331550490718007050981609998537494498966722688887118892576823391623144127583713449762017223476181213435986267249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (237247741213628233509923782234201128735751318849696334702463914352629061710537631497385471589846645027132683714282347209658346137487936801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31571876466868493235480002484192531349653198230876976178284565595604470409732716255985349600038001 : Int) * (31612590014060487601 : Int) * (237247741213628233509923782234201128735751318849696334702463914352629061710537631497385471589846645027132683714282347209658346137487936801 : Int) = (998068786721678238173710908166778922831171483400041777739117734413092425236680204883018149553998460121574622189325601 : Int) * 3015331550490718007050981609998537494498966722688887118892576823391623144127583713449762017223476181213435986267249 * 78680482474644721558449 := rfl
  have hBridge15 : (q11EdgeS003G012082F00LogP5 * (q11EdgeS003G012082F00LogY ^ 2)) = N3.frac (998068786721678238173710908166778922831171483400041777739117734413092425236680204883018149553998460121574622189325601) (237247741213628233509923782234201128735751318849696334702463914352629061710537631497385471589846645027132683714282347209658346137487936801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (237247741213628233509923782234201128735751318849696334702463914352629061710537631497385471589846645027132683714282347209658346137487936801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (237247741213628233509923782234201128735751318849696334702463914352629061710537631497385471589846645027132683714282347209658346137487936801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (998068786721678238173710908166778922831171483400041777739117734413092425236680204883018149553998460121574622189325601 : Int) * 237247741213628233509923782234201128735751318849696334702463914352629061710537631497385471589846645027132683714282347209658346137487936801 = (998068786721678238173710908166778922831171483400041777739117734413092425236680204883018149553998460121574622189325601 : Int) * 237247741213628233509923782234201128735751318849696334702463914352629061710537631497385471589846645027132683714282347209658346137487936801 := rfl
  have hBridge19 : (q11EdgeS003G012082F00LogP5 * (q11EdgeS003G012082F00LogY ^ 2)) = q11EdgeS003G012082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F00LogY ^ 2) 5 q11EdgeS003G012082F00LogP5 q11EdgeS003G012082F00LogP6 q11EdgeS003G012082F00LogP5_exact hBridge19
def q11EdgeS003G012082F00LogPositive : QI := ⟨((582613628301 : Rat) / 274877906944), ((1165227256603 : Rat) / 549755813888)⟩
theorem q11EdgeS003G012082F00LogPositive_exact : logPos q11EdgeS003G012082F00LogArgument q11EdgeS003G012082F00LogK = q11EdgeS003G012082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082F00LogArgument q11EdgeS003G012082F00LogK q11EdgeS003G012082F00LogDown q11EdgeS003G012082F00LogUp q11EdgeS003G012082F00LogY q11EdgeS003G012082F00LogH0 q11EdgeS003G012082F00LogP6 q11EdgeS003G012082F00LogPositive
    q11EdgeS003G012082F00LogDown_exact q11EdgeS003G012082F00LogUp_exact q11EdgeS003G012082F00LogY_exact q11EdgeS003G012082F00LogH0_exact q11EdgeS003G012082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F00LogDown = N3.frac (143061460921) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G012082F00LogUp = N3.frac (1144491687369) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G012082F00LogY = N3.frac (5622507449) (280500414393) := rfl
  have hBridge7 : q11EdgeS003G012082F00LogH0 = N3.frac (129006462439236605959101435225236174264690104370383780377456198486265059487531543254830378783450186991198337936498412) (128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985) := rfl
  have hBridge8 : q11EdgeS003G012082F00LogP6 = N3.frac (998068786721678238173710908166778922831171483400041777739117734413092425236680204883018149553998460121574622189325601) (237247741213628233509923782234201128735751318849696334702463914352629061710537631497385471589846645027132683714282347209658346137487936801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (143061460921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143061460920 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (280500414393 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280500414392 rfl
  have hInt15 : (0 : Int) * 280500414393 ≤ (5622507449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5622507449 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G012082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5622507449 : Int) * (129006462439236605959101435225236174264690104370383780377456198486265059487531543254830378783450186991198337936498412 : Int) * (36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105 : Int) = (725339796033746526878525608900481382587482209499070260161027507660247821157074224572749509941440234278455552484381610446670988 : Int) * 280500414393 * 128989182993214048079403102205492992820233576470580171197071341889530545609902192186462041847893147751908094968098985 := rfl
  have hBridge21 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogH0) = N3.frac (725339796033746526878525608900481382587482209499070260161027507660247821157074224572749509941440234278455552484381610446670988) (36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (725339796033746526878525608900481382587482209499070260161027507660247821157074224572749509941440234278455552484381610446670988 : Int) * (36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105 : Int) = (1450679592067493053757051217800962765174964418998140520322055015320495642314148449145499019882880468556911104968763220893341976 : Int) * 1 * 36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogH0)) = N3.frac (1450679592067493053757051217800962765174964418998140520322055015320495642314148449145499019882880468556911104968763220893341976) (36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (237247741213628233509923782234201128735751318849696334702463914352629061710537631497385471589846645027132683714282347209658346137487936801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (66548089724225944238578189794539307987686585131536093966254354334041312138820575049837353877009712461431490510450400804913873343516397224719094776793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5622507449 : Int) * (998068786721678238173710908166778922831171483400041777739117734413092425236680204883018149553998460121574622189325601 : Int) * (66548089724225944238578189794539307987686585131536093966254354334041312138820575049837353877009712461431490510450400804913873343516397224719094776793 : Int) = (5611649187957028183912885737140269427954457834813114742249391840425615804018710039985615719469552369768082758868843879908901849 : Int) * 280500414393 * 237247741213628233509923782234201128735751318849696334702463914352629061710537631497385471589846645027132683714282347209658346137487936801 := rfl
  have hBridge31 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogP6) = N3.frac (5611649187957028183912885737140269427954457834813114742249391840425615804018710039985615719469552369768082758868843879908901849) (66548089724225944238578189794539307987686585131536093966254354334041312138820575049837353877009712461431490510450400804913873343516397224719094776793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (280500414393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (5622507449 : Int) * (5622507449 : Int) * (78680482474644721558449 : Int) = (31612590014060487601 : Int) * 280500414393 * 280500414393 := rfl
  have hBridge36 : (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) = N3.frac (31612590014060487601) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G012082F00LogY ^ 2) = (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogY) := pow_two q11EdgeS003G012082F00LogY
  have hBridge38 : (q11EdgeS003G012082F00LogY ^ 2) = N3.frac (31612590014060487601) (78680482474644721558449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 78680482474644721558449 - (31612590014060487601 : Int) * 1) * (78680482474644721558449 : Int) = (78648869884630661070848 : Int) * 1 * 78680482474644721558449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G012082F00LogY ^ 2)) = N3.frac (78648869884630661070848) (78680482474644721558449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (66548089724225944238578189794539307987686585131536093966254354334041312138820575049837353877009712461431490510450400804913873343516397224719094776793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (78680482474644721558449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (66521351740287566439983245535096269139445508145194317292636899053282746155015187297174308522618675657601149650381542673433675780476937947397526388736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (78648869884630661070848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5611649187957028183912885737140269427954457834813114742249391840425615804018710039985615719469552369768082758868843879908901849 : Int) * 78680482474644721558449 * (66521351740287566439983245535096269139445508145194317292636899053282746155015187297174308522618675657601149650381542673433675780476937947397526388736 : Int) = (5611649187957028183912885737140269427954457834813114742249391840425615804018710039985615719469552369768082758868843879908901849 : Int) * 66548089724225944238578189794539307987686585131536093966254354334041312138820575049837353877009712461431490510450400804913873343516397224719094776793 * (78648869884630661070848 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogP6) / ((1 : Rat) - (q11EdgeS003G012082F00LogY ^ 2))) = N3.frac (5611649187957028183912885737140269427954457834813114742249391840425615804018710039985615719469552369768082758868843879908901849) (66521351740287566439983245535096269139445508145194317292636899053282746155015187297174308522618675657601149650381542673433675780476937947397526388736) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (66521351740287566439983245535096269139445508145194317292636899053282746155015187297174308522618675657601149650381542673433675780476937947397526388736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (33260675870143783219991622767548134569722754072597158646318449526641373077507593648587154261309337828800574825190771336716837890238468973698763194368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5611649187957028183912885737140269427954457834813114742249391840425615804018710039985615719469552369768082758868843879908901849 : Int) * (33260675870143783219991622767548134569722754072597158646318449526641373077507593648587154261309337828800574825190771336716837890238468973698763194368 : Int) = (5611649187957028183912885737140269427954457834813114742249391840425615804018710039985615719469552369768082758868843879908901849 : Int) * 1 * 66521351740287566439983245535096269139445508145194317292636899053282746155015187297174308522618675657601149650381542673433675780476937947397526388736 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogP6) / ((1 : Rat) - (q11EdgeS003G012082F00LogY ^ 2)))) = N3.frac (5611649187957028183912885737140269427954457834813114742249391840425615804018710039985615719469552369768082758868843879908901849) (33260675870143783219991622767548134569722754072597158646318449526641373077507593648587154261309337828800574825190771336716837890238468973698763194368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS003G012082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G012082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G012082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G012082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1144491687369 : Int) * 137438953472 - (143061460921 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G012082F00LogUp - q11EdgeS003G012082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1144491687368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (143061460921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1144491687368 : Int) = (1 : Int) * 1099511627776 * (143061460921 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G012082F00LogUp - q11EdgeS003G012082F00LogDown) / q11EdgeS003G012082F00LogDown) = N3.frac (1) (1144491687368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (33260675870143783219991622767548134569722754072597158646318449526641373077507593648587154261309337828800574825190771336716837890238468973698763194368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1450679592067493053757051217800962765174964418998140520322055015320495642314148449145499019882880468556911104968763220893341976 : Int) * 33260675870143783219991622767548134569722754072597158646318449526641373077507593648587154261309337828800574825190771336716837890238468973698763194368 - (5611649187957028183912885737140269427954457834813114742249391840425615804018710039985615719469552369768082758868843879908901849 : Int) * 36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105) * (12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680 : Int) = (513424397163624060939851951046298543203900462327163629665191160324439640360702048997075296198951698613538107573690367315751047202517410414234400208551 : Int) * 36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105 * 33260675870143783219991622767548134569722754072597158646318449526641373077507593648587154261309337828800574825190771336716837890238468973698763194368 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogP6) / ((1 : Rat) - (q11EdgeS003G012082F00LogY ^ 2))))) = N3.frac (513424397163624060939851951046298543203900462327163629665191160324439640360702048997075296198951698613538107573690367315751047202517410414234400208551) (12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G012082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1221214314461265233964612461615184002813650161547651870616207415366833556636850696058850707111749178322622423906178184951399096273594909179117568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((513424397163624060939851951046298543203900462327163629665191160324439640360702048997075296198951698613538107573690367315751047202517410414234400208551 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680) * (1221214314461265233964612461615184002813650161547651870616207415366833556636850696058850707111749178322622423906178184951399096273594909179117568000000000000000000000 : Int) = (2588407742883948347764849930096344487800439251584384414671166854954115392993112613829730263404669058387534321226067290729509541330329156267592087390960006002425597943 : Int) * 12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogP6) / ((1 : Rat) - (q11EdgeS003G012082F00LogY ^ 2))))) + ((q11EdgeS003G012082F00LogK : Rat) * L2.lo)) = N3.frac (2588407742883948347764849930096344487800439251584384414671166854954115392993112613829730263404669058387534321226067290729509541330329156267592087390960006002425597943) (1221214314461265233964612461615184002813650161547651870616207415366833556636850696058850707111749178322622423906178184951399096273594909179117568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (33260675870143783219991622767548134569722754072597158646318449526641373077507593648587154261309337828800574825190771336716837890238468973698763194368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1450679592067493053757051217800962765174964418998140520322055015320495642314148449145499019882880468556911104968763220893341976 : Int) * 33260675870143783219991622767548134569722754072597158646318449526641373077507593648587154261309337828800574825190771336716837890238468973698763194368 + (5611649187957028183912885737140269427954457834813114742249391840425615804018710039985615719469552369768082758868843879908901849 : Int) * 36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105) * (12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680 : Int) = (513424397163624060944172920921025454905513384344761637124716092857245738712234080714203020368046105344327031677681922640472470926846420201764254632281 : Int) * 36181519281811048593221595936730516726933291955050192393907394267997897671808951832501729462898935418395396995002963407942691105 * 33260675870143783219991622767548134569722754072597158646318449526641373077507593648587154261309337828800574825190771336716837890238468973698763194368 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogP6) / ((1 : Rat) - (q11EdgeS003G012082F00LogY ^ 2))))) = N3.frac (513424397163624060944172920921025454905513384344761637124716092857245738712234080714203020368046105344327031677681922640472470926846420201764254632281) (12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1144491687368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((513424397163624060944172920921025454905513384344761637124716092857245738712234080714203020368046105344327031677681922640472470926846420201764254632281 : Int) * 1144491687368 + (1 : Int) * 12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680) * (12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680 : Int) = (513424397174812748770690894938898911357214636269291517619796447299910233690655356466799547596251767593601552931898072736586627961580716877315021982041 : Int) * 12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680 * 1144491687368 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogP6) / ((1 : Rat) - (q11EdgeS003G012082F00LogY ^ 2))))) + ((q11EdgeS003G012082F00LogUp - q11EdgeS003G012082F00LogDown) / q11EdgeS003G012082F00LogDown)) = N3.frac (513424397174812748770690894938898911357214636269291517619796447299910233690655356466799547596251767593601552931898072736586627961580716877315021982041) (12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G012082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1221214314461265233964612461615184002813650161547651870616207415366833556636850696058850707111749178322622423906178184951399096273594909179117568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((513424397174812748770690894938898911357214636269291517619796447299910233690655356466799547596251767593601552931898072736586627961580716877315021982041 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680) * (1221214314461265233964612461615184002813650161547651870616207415366833556636850696058850707111749178322622423906178184951399096273594909179117568000000000000000000000 : Int) = (2588407742885015384190369398835149918953965986722194738708970034497545751075545467211172813806530376941857671038576826577469083097655382249970910627112219257794981897 : Int) * 12805360210005356539696774765506031809343260317949906078832603067756928634840423554706054390604095064088221307698446964635982587741810554874023829831680 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogP6) / ((1 : Rat) - (q11EdgeS003G012082F00LogY ^ 2))))) + ((q11EdgeS003G012082F00LogUp - q11EdgeS003G012082F00LogDown) / q11EdgeS003G012082F00LogDown)) + ((q11EdgeS003G012082F00LogK : Rat) * L2.hi)) = N3.frac (2588407742885015384190369398835149918953965986722194738708970034497545751075545467211172813806530376941857671038576826577469083097655382249970910627112219257794981897) (1221214314461265233964612461615184002813650161547651870616207415366833556636850696058850707111749178322622423906178184951399096273594909179117568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1221214314461265233964612461615184002813650161547651870616207415366833556636850696058850707111749178322622423906178184951399096273594909179117568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2330454513204 : Int) * 1221214314461265233964612461615184002813650161547651870616207415366833556636850696058850707111749178322622423906178184951399096273594909179117568000000000000000000000 ≤ (2588407742883948347764849930096344487800439251584384414671166854954115392993112613829730263404669058387534321226067290729509541330329156267592087390960006002425597943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 747680179905776720665769436732681801460695411866000772488780220971342497347325241254307989465017193373500733916211001227204655539825467487713235041699798638047264768 rfl
  have hInt114 : (2588407742883948347764849930096344487800439251584384414671166854954115392993112613829730263404669058387534321226067290729509541330329156267592087390960006002425597943 : Int) * 1099511627776 < ((2330454513204 : Int)+1) * 1221214314461265233964612461615184002813650161547651870616207415366833556636850696058850707111749178322622423906178184951399096273594909179117568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473534134555488513298843024882502201352954749681651098127427194395491059289525454804542717646731984949121689989967183724194440733769441691404332958300201361952735231 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogP6) / ((1 : Rat) - (q11EdgeS003G012082F00LogY ^ 2))))) + ((q11EdgeS003G012082F00LogK : Rat) * L2.lo))) = N3.frac (2330454513204) 1099511627776 := root129_rdn_cert (2330454513204 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1221214314461265233964612461615184002813650161547651870616207415366833556636850696058850707111749178322622423906178184951399096273594909179117568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2330454513206 : Int)-1) * 1221214314461265233964612461615184002813650161547651870616207415366833556636850696058850707111749178322622423906178184951399096273594909179117568000000000000000000000 < (2588407742885015384190369398835149918953965986722194738708970034497545751075545467211172813806530376941857671038576826577469083097655382249970910627112219257794981897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 699684822563707146083862360481179713155690317461343800778070307714813552360718968574918586227005449648302477722253033059724140366395187361687714357975122054922371071 rfl
  have hInt118 : (2588407742885015384190369398835149918953965986722194738708970034497545751075545467211172813806530376941857671038576826577469083097655382249970910627112219257794981897 : Int) * 1099511627776 ≤ (2330454513206 : Int) * 1221214314461265233964612461615184002813650161547651870616207415366833556636850696058850707111749178322622423906178184951399096273594909179117568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 521529491897558087880750101134004289657959844086308069838137107652020004276131727483932120884743728674319946183925151891674955907199721817429853642024877945077628928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogP6) / ((1 : Rat) - (q11EdgeS003G012082F00LogY ^ 2))))) + ((q11EdgeS003G012082F00LogUp - q11EdgeS003G012082F00LogDown) / q11EdgeS003G012082F00LogDown)) + ((q11EdgeS003G012082F00LogK : Rat) * L2.hi))) = N3.frac (2330454513206) 1099511627776 := root129_rup_cert (2330454513206 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G012082F00LogPositive.lo = N3.frac (582613628301) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G012082F00LogPositive.hi = N3.frac (1165227256603) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2330454513204 : Int) * 274877906944 = (582613628301 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogP6) / ((1 : Rat) - (q11EdgeS003G012082F00LogY ^ 2))))) + ((q11EdgeS003G012082F00LogK : Rat) * L2.lo))) = q11EdgeS003G012082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2330454513206 : Int) * 549755813888 = (1165227256603 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082F00LogY * q11EdgeS003G012082F00LogP6) / ((1 : Rat) - (q11EdgeS003G012082F00LogY ^ 2))))) + ((q11EdgeS003G012082F00LogUp - q11EdgeS003G012082F00LogDown) / q11EdgeS003G012082F00LogDown)) + ((q11EdgeS003G012082F00LogK : Rat) * L2.hi))) = q11EdgeS003G012082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G012082F00LogValue : QI := ⟨((582613628301 : Rat) / 274877906944), ((1165227256603 : Rat) / 549755813888)⟩
theorem q11EdgeS003G012082F00LogValue_exact : logI q11EdgeS003G012082F00LogArgument = q11EdgeS003G012082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082F00LogArgument q11EdgeS003G012082F00LogK q11EdgeS003G012082F00LogPositive q11EdgeS003G012082F00LogValue q11EdgeS003G012082F00LogK_exact q11EdgeS003G012082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F00LogArgument = N3.frac (213480129041718915039019430960200012385166841) (25636259176358429956649613388488696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt7 : (0 : Int) * 25636259176358429956649613388488696025000000 < (213480129041718915039019430960200012385166841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213480129041718915039019430960200012385166840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082F00LogPositive.lo = N3.frac (582613628301) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G012082F00LogPositive.hi = N3.frac (1165227256603) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G012082F00LogValue.lo = N3.frac (582613628301) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G012082F00LogValue.hi = N3.frac (1165227256603) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (582613628301 : Int) * 274877906944 = (582613628301 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G012082F00LogPositive.lo = q11EdgeS003G012082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1165227256603 : Int) * 549755813888 = (1165227256603 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G012082F00LogPositive.hi = q11EdgeS003G012082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082F00AtanMagnitude : Rat := ((14554116511771482679221 : Rat) / 1287564213350000000000)
def q11EdgeS003G012082F00AtanReduced : Rat := ((1287564213350000000000 : Rat) / 14554116511771482679221)
def q11EdgeS003G012082F00AtanRatio : Rat := ((1287564213350000000000 : Rat) / 14554116511771482679221)
def q11EdgeS003G012082F00AtanDown : Rat := ((48635443551 : Rat) / 549755813888)
def q11EdgeS003G012082F00AtanUp : Rat := ((97270887103 : Rat) / 1099511627776)
def q11EdgeS003G012082F00AtanIndex : Nat := 0
theorem q11EdgeS003G012082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082F00AtanArgument = q11EdgeS003G012082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082F00AtanArgument = N3.frac (14554116511771482679221) (1287564213350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (0 : Int) * 1287564213350000000000 ≤ (14554116511771482679221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14554116511771482679221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082F00AtanMagnitude = N3.frac (14554116511771482679221) (1287564213350000000000) := rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14554116511771482679221 : Int) * 1287564213350000000000 = (14554116511771482679221 : Int) * 1287564213350000000000 := rfl
  have hBridge11 : q11EdgeS003G012082F00AtanArgument = q11EdgeS003G012082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082F00AtanMagnitude = q11EdgeS003G012082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G012082F00AtanMagnitude = N3.frac (14554116511771482679221) (1287564213350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (1 : Int) * 1287564213350000000000 < (14554116511771482679221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13266552298421482679220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14554116511771482679221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14554116511771482679221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1287564213350000000000 * (14554116511771482679221 : Int) = (1287564213350000000000 : Int) * 1 * (14554116511771482679221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082F00AtanMagnitude) = N3.frac (1287564213350000000000) (14554116511771482679221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082F00AtanReduced = N3.frac (1287564213350000000000) (14554116511771482679221) := rfl
  have hInt14 : (14554116511771482679221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14554116511771482679221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1287564213350000000000 : Int) * 14554116511771482679221 = (1287564213350000000000 : Int) * 14554116511771482679221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082F00AtanMagnitude) = q11EdgeS003G012082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082F00AtanIndex_exact : atIdx q11EdgeS003G012082F00AtanReduced = q11EdgeS003G012082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G012082F00AtanReduced = N3.frac (1287564213350000000000) (14554116511771482679221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14554116511771482679221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14554116511771482679220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1287564213350000000000 : Int) * 8 < (1 : Int) * 14554116511771482679221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4253602804971482679220 rfl
  have hBridge13 : q11EdgeS003G012082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G012082F00AtanIndex]
theorem q11EdgeS003G012082F00AtanRatio_exact : (q11EdgeS003G012082F00AtanReduced - (q11EdgeS003G012082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082F00AtanReduced * ((q11EdgeS003G012082F00AtanIndex : Rat) / 4)) = q11EdgeS003G012082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G012082F00AtanReduced = N3.frac (1287564213350000000000) (14554116511771482679221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G012082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G012082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G012082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14554116511771482679221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14554116511771482679221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1287564213350000000000 : Int) * 1 - (0 : Int) * 14554116511771482679221) * (14554116511771482679221 : Int) = (1287564213350000000000 : Int) * 14554116511771482679221 * 1 := rfl
  have hBridge16 : (q11EdgeS003G012082F00AtanReduced - ((q11EdgeS003G012082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (1287564213350000000000) (14554116511771482679221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14554116511771482679221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1287564213350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14554116511771482679221 * 1 := rfl
  have hBridge22 : (q11EdgeS003G012082F00AtanReduced * ((q11EdgeS003G012082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082F00AtanReduced * ((q11EdgeS003G012082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14554116511771482679221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14554116511771482679221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1287564213350000000000 : Int) * 1 * (14554116511771482679221 : Int) = (1287564213350000000000 : Int) * 14554116511771482679221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082F00AtanReduced - ((q11EdgeS003G012082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082F00AtanReduced * ((q11EdgeS003G012082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1287564213350000000000) (14554116511771482679221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082F00AtanRatio = N3.frac (1287564213350000000000) (14554116511771482679221) := rfl
  have hInt35 : (14554116511771482679221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14554116511771482679221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1287564213350000000000 : Int) * 14554116511771482679221 = (1287564213350000000000 : Int) * 14554116511771482679221 := rfl
  have hBridge38 : ((q11EdgeS003G012082F00AtanReduced - ((q11EdgeS003G012082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082F00AtanReduced * ((q11EdgeS003G012082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082F00AtanDown_exact : rdn q11EdgeS003G012082F00AtanRatio = q11EdgeS003G012082F00AtanDown := by
  have hBridge1 : q11EdgeS003G012082F00AtanRatio = N3.frac (1287564213350000000000) (14554116511771482679221) := rfl
  have hInt2 : 0 < (14554116511771482679221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97270887102 : Int) * 14554116511771482679221 ≤ (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 705504295945627692458 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 < ((97270887102 : Int)+1) * 14554116511771482679221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13848612215825854986762 rfl
  have hBridge5 : (rdn q11EdgeS003G012082F00AtanRatio) = N3.frac (97270887102) 1099511627776 := root129_rdn_cert (97270887102 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97270887102 : Int) * 549755813888 = (48635443551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082F00AtanRatio) = q11EdgeS003G012082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082F00AtanUp_exact : rup q11EdgeS003G012082F00AtanRatio = q11EdgeS003G012082F00AtanUp := by
  have hBridge1 : q11EdgeS003G012082F00AtanRatio = N3.frac (1287564213350000000000) (14554116511771482679221) := rfl
  have hInt2 : 0 < (14554116511771482679221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97270887103 : Int)-1) * 14554116511771482679221 < (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 705504295945627692457 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 ≤ (97270887103 : Int) * 14554116511771482679221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13848612215825854986763 rfl
  have hBridge5 : (rup q11EdgeS003G012082F00AtanRatio) = N3.frac (97270887103) 1099511627776 := root129_rup_cert (97270887103 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082F00AtanUp = N3.frac (97270887103) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97270887103 : Int) * 1099511627776 = (97270887103 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082F00AtanRatio) = q11EdgeS003G012082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082F00AtanH0 : Rat := ((968344442990972866575109236495729125884708250968298357537518490898745242787100102471760871276088102138796770543137666333 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G012082F00AtanH1 : Rat := ((3197323370052343442902328979168680465545899343860326421250674617343098702385813617152847559798121 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G012082F00AtanH2 : Rat := ((2113926156921738686060804821809336348106072916202072841576925808795974813 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G012082F00AtanH3 : Rat := ((998705173245860056989334095300460649534027080071 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G012082F00AtanH4 : Rat := ((3303257346615607663035575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G012082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082F00AtanP1 : Rat := ((2365406369402507489601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G012082F00AtanP2 : Rat := ((5595147292409951720106825616722899123139201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G012082F00AtanP3 : Rat := ((13234797043211693848338952622378508668550194049476692964982948801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G012082F00AtanP4 : Rat := ((31305673223762413777380955013065262977085588258610426243544433143381057690660822918401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G012082F00AtanP5 : Rat := ((74050638841921143631396113036800875137594966681912329043574351131781882472286433170370934951615392979048001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G012082F00AtanP6 : Rat := ((175159852775004994085080135542168919780512834311491425715164216949459416532801813653302307297052217952428005349784060673387337601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G012082F00AtanH6_exact : hsum (-q11EdgeS003G012082F00AtanDown ^ 2) 6 0 = q11EdgeS003G012082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48635443551 : Int) * (48635443551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00AtanDown ^ 2) = (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) := pow_two q11EdgeS003G012082F00AtanDown
  have hBridge8 : (q11EdgeS003G012082F00AtanDown ^ 2) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F00AtanDown ^ 2)) = N3.frac (-2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082F00AtanH5_exact : hsum (-q11EdgeS003G012082F00AtanDown ^ 2) 5 1 = q11EdgeS003G012082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48635443551 : Int) * (48635443551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00AtanDown ^ 2) = (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) := pow_two q11EdgeS003G012082F00AtanDown
  have hBridge8 : (q11EdgeS003G012082F00AtanDown ^ 2) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F00AtanDown ^ 2)) = N3.frac (-2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2365406369402507489601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH6)) = q11EdgeS003G012082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F00AtanDown ^ 2) 5 0 q11EdgeS003G012082F00AtanH6 q11EdgeS003G012082F00AtanH5 q11EdgeS003G012082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_64e3c9b644b6a404 : q11EdgeS003G012082F00AtanH4 = N3.frac (3303257346615607663035575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanH4_exact : hsum (-q11EdgeS003G012082F00AtanDown ^ 2) 4 2 = q11EdgeS003G012082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48635443551 : Int) * (48635443551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00AtanDown ^ 2) = (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) := pow_two q11EdgeS003G012082F00AtanDown
  have hBridge8 : (q11EdgeS003G012082F00AtanDown ^ 2) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F00AtanDown ^ 2)) = N3.frac (-2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F00AtanH4 = N3.frac (3303257346615607663035575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_64e3c9b644b6a404
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2365406369402507489601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2365406369402507489601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH5) = N3.frac (-2365406369402507489601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2365406369402507489601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303257346615607663035575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH5)) = N3.frac (3303257346615607663035575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303257346615607663035575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303257346615607663035575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH5)) = q11EdgeS003G012082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F00AtanDown ^ 2) 4 1 q11EdgeS003G012082F00AtanH5 q11EdgeS003G012082F00AtanH4 q11EdgeS003G012082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_862bb4d77e8bbebc : q11EdgeS003G012082F00AtanH3 = N3.frac (998705173245860056989334095300460649534027080071) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanH3_exact : hsum (-q11EdgeS003G012082F00AtanDown ^ 2) 3 3 = q11EdgeS003G012082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48635443551 : Int) * (48635443551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00AtanDown ^ 2) = (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) := pow_two q11EdgeS003G012082F00AtanDown
  have hBridge8 : (q11EdgeS003G012082F00AtanDown ^ 2) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F00AtanDown ^ 2)) = N3.frac (-2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F00AtanH3 = N3.frac (998705173245860056989334095300460649534027080071) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_862bb4d77e8bbebc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F00AtanH4 = N3.frac (3303257346615607663035575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_64e3c9b644b6a404
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2365406369402507489601 : Int) * (3303257346615607663035575 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-868171774162242753671318170283418068489506175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH4) = N3.frac (-868171774162242753671318170283418068489506175) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-868171774162242753671318170283418068489506175 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998705173245860056989334095300460649534027080071 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH4)) = N3.frac (998705173245860056989334095300460649534027080071) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998705173245860056989334095300460649534027080071 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998705173245860056989334095300460649534027080071 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH4)) = q11EdgeS003G012082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F00AtanDown ^ 2) 3 2 q11EdgeS003G012082F00AtanH4 q11EdgeS003G012082F00AtanH3 q11EdgeS003G012082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2a85b8866256dd1a : q11EdgeS003G012082F00AtanH2 = N3.frac (2113926156921738686060804821809336348106072916202072841576925808795974813) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanH2_exact : hsum (-q11EdgeS003G012082F00AtanDown ^ 2) 2 4 = q11EdgeS003G012082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48635443551 : Int) * (48635443551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00AtanDown ^ 2) = (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) := pow_two q11EdgeS003G012082F00AtanDown
  have hBridge8 : (q11EdgeS003G012082F00AtanDown ^ 2) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F00AtanDown ^ 2)) = N3.frac (-2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F00AtanH2 = N3.frac (2113926156921738686060804821809336348106072916202072841576925808795974813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2a85b8866256dd1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F00AtanH3 = N3.frac (998705173245860056989334095300460649534027080071) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_862bb4d77e8bbebc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2365406369402507489601 : Int) * (998705173245860056989334095300460649534027080071 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2362343577950992093819996754397498249773729445281243482626330426841671 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH3) = N3.frac (-2362343577950992093819996754397498249773729445281243482626330426841671) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2362343577950992093819996754397498249773729445281243482626330426841671 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2113926156921738686060804821809336348106072916202072841576925808795974813 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH3)) = N3.frac (2113926156921738686060804821809336348106072916202072841576925808795974813) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2113926156921738686060804821809336348106072916202072841576925808795974813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2113926156921738686060804821809336348106072916202072841576925808795974813 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH3)) = q11EdgeS003G012082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F00AtanDown ^ 2) 2 3 q11EdgeS003G012082F00AtanH3 q11EdgeS003G012082F00AtanH2 q11EdgeS003G012082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6e94fd4042617ff0 : q11EdgeS003G012082F00AtanH1 = N3.frac (3197323370052343442902328979168680465545899343860326421250674617343098702385813617152847559798121) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanH1_exact : hsum (-q11EdgeS003G012082F00AtanDown ^ 2) 1 5 = q11EdgeS003G012082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48635443551 : Int) * (48635443551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00AtanDown ^ 2) = (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) := pow_two q11EdgeS003G012082F00AtanDown
  have hBridge8 : (q11EdgeS003G012082F00AtanDown ^ 2) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F00AtanDown ^ 2)) = N3.frac (-2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F00AtanH1 = N3.frac (3197323370052343442902328979168680465545899343860326421250674617343098702385813617152847559798121) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6e94fd4042617ff0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F00AtanH2 = N3.frac (2113926156921738686060804821809336348106072916202072841576925808795974813) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2a85b8866256dd1a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2365406369402507489601 : Int) * (2113926156921738686060804821809336348106072916202072841576925808795974813 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5000294396029245233186377875124173101941418071702802850831141890262144029659278343374255419613 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH2) = N3.frac (-5000294396029245233186377875124173101941418071702802850831141890262144029659278343374255419613) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5000294396029245233186377875124173101941418071702802850831141890262144029659278343374255419613 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3197323370052343442902328979168680465545899343860326421250674617343098702385813617152847559798121 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH2)) = N3.frac (3197323370052343442902328979168680465545899343860326421250674617343098702385813617152847559798121) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3197323370052343442902328979168680465545899343860326421250674617343098702385813617152847559798121 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3197323370052343442902328979168680465545899343860326421250674617343098702385813617152847559798121 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH2)) = q11EdgeS003G012082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F00AtanDown ^ 2) 1 4 q11EdgeS003G012082F00AtanH2 q11EdgeS003G012082F00AtanH1 q11EdgeS003G012082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a3f4045ce498d553 : q11EdgeS003G012082F00AtanH0 = N3.frac (968344442990972866575109236495729125884708250968298357537518490898745242787100102471760871276088102138796770543137666333) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanH0_exact : hsum (-q11EdgeS003G012082F00AtanDown ^ 2) 0 6 = q11EdgeS003G012082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48635443551 : Int) * (48635443551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082F00AtanDown ^ 2) = (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) := pow_two q11EdgeS003G012082F00AtanDown
  have hBridge8 : (q11EdgeS003G012082F00AtanDown ^ 2) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082F00AtanDown ^ 2)) = N3.frac (-2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082F00AtanH0 = N3.frac (968344442990972866575109236495729125884708250968298357537518490898745242787100102471760871276088102138796770543137666333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a3f4045ce498d553
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082F00AtanH1 = N3.frac (3197323370052343442902328979168680465545899343860326421250674617343098702385813617152847559798121) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6e94fd4042617ff0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2365406369402507489601 : Int) * (3197323370052343442902328979168680465545899343860326421250674617343098702385813617152847559798121 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2520989688187101215446311571809518272456524655970248360727458581869341662591166993486649244276219250678543138022279907 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH1) = N3.frac (-2520989688187101215446311571809518272456524655970248360727458581869341662591166993486649244276219250678543138022279907) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2520989688187101215446311571809518272456524655970248360727458581869341662591166993486649244276219250678543138022279907 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968344442990972866575109236495729125884708250968298357537518490898745242787100102471760871276088102138796770543137666333 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH1)) = N3.frac (968344442990972866575109236495729125884708250968298357537518490898745242787100102471760871276088102138796770543137666333) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968344442990972866575109236495729125884708250968298357537518490898745242787100102471760871276088102138796770543137666333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968344442990972866575109236495729125884708250968298357537518490898745242787100102471760871276088102138796770543137666333 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082F00AtanDown ^ 2)) * q11EdgeS003G012082F00AtanH1)) = q11EdgeS003G012082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082F00AtanDown ^ 2) 0 5 q11EdgeS003G012082F00AtanH1 q11EdgeS003G012082F00AtanH0 q11EdgeS003G012082F00AtanH1_exact hBridge33
theorem q11EdgeS003G012082F00AtanP0_exact : (q11EdgeS003G012082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G012082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7088467cdbd16626 : q11EdgeS003G012082F00AtanP1 = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanP1_exact : (q11EdgeS003G012082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G012082F00AtanP1 = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7088467cdbd16626
  have hBridge2 : q11EdgeS003G012082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48635443551 : Int) * (48635443551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F00AtanDown ^ 2) = (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) := pow_two q11EdgeS003G012082F00AtanDown
  have hBridge10 : (q11EdgeS003G012082F00AtanDown ^ 2) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2365406369402507489601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F00AtanP0 * (q11EdgeS003G012082F00AtanDown ^ 2)) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2365406369402507489601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2365406369402507489601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F00AtanP0 * (q11EdgeS003G012082F00AtanDown ^ 2)) = q11EdgeS003G012082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F00AtanDown ^ 2) 0 q11EdgeS003G012082F00AtanP0 q11EdgeS003G012082F00AtanP1 q11EdgeS003G012082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7aa92c1cb0c6e4e6 : q11EdgeS003G012082F00AtanP2 = N3.frac (5595147292409951720106825616722899123139201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanP2_exact : (q11EdgeS003G012082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G012082F00AtanP2 = N3.frac (5595147292409951720106825616722899123139201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7aa92c1cb0c6e4e6
  have hBridge2 : q11EdgeS003G012082F00AtanP1 = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7088467cdbd16626
  have hBridge3 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48635443551 : Int) * (48635443551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F00AtanDown ^ 2) = (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) := pow_two q11EdgeS003G012082F00AtanDown
  have hBridge10 : (q11EdgeS003G012082F00AtanDown ^ 2) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2365406369402507489601 : Int) * (2365406369402507489601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5595147292409951720106825616722899123139201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F00AtanP1 * (q11EdgeS003G012082F00AtanDown ^ 2)) = N3.frac (5595147292409951720106825616722899123139201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5595147292409951720106825616722899123139201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5595147292409951720106825616722899123139201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F00AtanP1 * (q11EdgeS003G012082F00AtanDown ^ 2)) = q11EdgeS003G012082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F00AtanDown ^ 2) 1 q11EdgeS003G012082F00AtanP1 q11EdgeS003G012082F00AtanP2 q11EdgeS003G012082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7649938670afeef4 : q11EdgeS003G012082F00AtanP3 = N3.frac (13234797043211693848338952622378508668550194049476692964982948801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanP3_exact : (q11EdgeS003G012082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G012082F00AtanP3 = N3.frac (13234797043211693848338952622378508668550194049476692964982948801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7649938670afeef4
  have hBridge2 : q11EdgeS003G012082F00AtanP2 = N3.frac (5595147292409951720106825616722899123139201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7aa92c1cb0c6e4e6
  have hBridge3 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48635443551 : Int) * (48635443551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F00AtanDown ^ 2) = (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) := pow_two q11EdgeS003G012082F00AtanDown
  have hBridge10 : (q11EdgeS003G012082F00AtanDown ^ 2) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5595147292409951720106825616722899123139201 : Int) * (2365406369402507489601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13234797043211693848338952622378508668550194049476692964982948801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F00AtanP2 * (q11EdgeS003G012082F00AtanDown ^ 2)) = N3.frac (13234797043211693848338952622378508668550194049476692964982948801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13234797043211693848338952622378508668550194049476692964982948801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13234797043211693848338952622378508668550194049476692964982948801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F00AtanP2 * (q11EdgeS003G012082F00AtanDown ^ 2)) = q11EdgeS003G012082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F00AtanDown ^ 2) 2 q11EdgeS003G012082F00AtanP2 q11EdgeS003G012082F00AtanP3 q11EdgeS003G012082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f4c0d643dd2b5990 : q11EdgeS003G012082F00AtanP4 = N3.frac (31305673223762413777380955013065262977085588258610426243544433143381057690660822918401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanP4_exact : (q11EdgeS003G012082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G012082F00AtanP4 = N3.frac (31305673223762413777380955013065262977085588258610426243544433143381057690660822918401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f4c0d643dd2b5990
  have hBridge2 : q11EdgeS003G012082F00AtanP3 = N3.frac (13234797043211693848338952622378508668550194049476692964982948801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7649938670afeef4
  have hBridge3 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48635443551 : Int) * (48635443551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F00AtanDown ^ 2) = (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) := pow_two q11EdgeS003G012082F00AtanDown
  have hBridge10 : (q11EdgeS003G012082F00AtanDown ^ 2) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13234797043211693848338952622378508668550194049476692964982948801 : Int) * (2365406369402507489601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (31305673223762413777380955013065262977085588258610426243544433143381057690660822918401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F00AtanP3 * (q11EdgeS003G012082F00AtanDown ^ 2)) = N3.frac (31305673223762413777380955013065262977085588258610426243544433143381057690660822918401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31305673223762413777380955013065262977085588258610426243544433143381057690660822918401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (31305673223762413777380955013065262977085588258610426243544433143381057690660822918401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F00AtanP3 * (q11EdgeS003G012082F00AtanDown ^ 2)) = q11EdgeS003G012082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F00AtanDown ^ 2) 3 q11EdgeS003G012082F00AtanP3 q11EdgeS003G012082F00AtanP4 q11EdgeS003G012082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ae9d621141c57a88 : q11EdgeS003G012082F00AtanP5 = N3.frac (74050638841921143631396113036800875137594966681912329043574351131781882472286433170370934951615392979048001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanP5_exact : (q11EdgeS003G012082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G012082F00AtanP5 = N3.frac (74050638841921143631396113036800875137594966681912329043574351131781882472286433170370934951615392979048001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ae9d621141c57a88
  have hBridge2 : q11EdgeS003G012082F00AtanP4 = N3.frac (31305673223762413777380955013065262977085588258610426243544433143381057690660822918401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f4c0d643dd2b5990
  have hBridge3 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48635443551 : Int) * (48635443551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F00AtanDown ^ 2) = (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) := pow_two q11EdgeS003G012082F00AtanDown
  have hBridge10 : (q11EdgeS003G012082F00AtanDown ^ 2) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31305673223762413777380955013065262977085588258610426243544433143381057690660822918401 : Int) * (2365406369402507489601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (74050638841921143631396113036800875137594966681912329043574351131781882472286433170370934951615392979048001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F00AtanP4 * (q11EdgeS003G012082F00AtanDown ^ 2)) = N3.frac (74050638841921143631396113036800875137594966681912329043574351131781882472286433170370934951615392979048001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74050638841921143631396113036800875137594966681912329043574351131781882472286433170370934951615392979048001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (74050638841921143631396113036800875137594966681912329043574351131781882472286433170370934951615392979048001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F00AtanP4 * (q11EdgeS003G012082F00AtanDown ^ 2)) = q11EdgeS003G012082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F00AtanDown ^ 2) 4 q11EdgeS003G012082F00AtanP4 q11EdgeS003G012082F00AtanP5 q11EdgeS003G012082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_73506c1320971991 : q11EdgeS003G012082F00AtanP6 = N3.frac (175159852775004994085080135542168919780512834311491425715164216949459416532801813653302307297052217952428005349784060673387337601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanP6_exact : (q11EdgeS003G012082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G012082F00AtanP6 = N3.frac (175159852775004994085080135542168919780512834311491425715164216949459416532801813653302307297052217952428005349784060673387337601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_73506c1320971991
  have hBridge2 : q11EdgeS003G012082F00AtanP5 = N3.frac (74050638841921143631396113036800875137594966681912329043574351131781882472286433170370934951615392979048001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ae9d621141c57a88
  have hBridge3 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48635443551 : Int) * (48635443551 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2365406369402507489601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082F00AtanDown ^ 2) = (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanDown) := pow_two q11EdgeS003G012082F00AtanDown
  have hBridge10 : (q11EdgeS003G012082F00AtanDown ^ 2) = N3.frac (2365406369402507489601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74050638841921143631396113036800875137594966681912329043574351131781882472286433170370934951615392979048001 : Int) * (2365406369402507489601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (175159852775004994085080135542168919780512834311491425715164216949459416532801813653302307297052217952428005349784060673387337601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082F00AtanP5 * (q11EdgeS003G012082F00AtanDown ^ 2)) = N3.frac (175159852775004994085080135542168919780512834311491425715164216949459416532801813653302307297052217952428005349784060673387337601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175159852775004994085080135542168919780512834311491425715164216949459416532801813653302307297052217952428005349784060673387337601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (175159852775004994085080135542168919780512834311491425715164216949459416532801813653302307297052217952428005349784060673387337601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082F00AtanP5 * (q11EdgeS003G012082F00AtanDown ^ 2)) = q11EdgeS003G012082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082F00AtanDown ^ 2) 5 q11EdgeS003G012082F00AtanP5 q11EdgeS003G012082F00AtanP6 q11EdgeS003G012082F00AtanP5_exact hBridge19
def q11EdgeS003G012082F00AtanSeries : QI := ⟨((185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641 : Rat) / (5005 * 2 ^ 507)), ((185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G012082F00AtanShifted : QI := ⟨((185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641 : Rat) / (5005 * 2 ^ 507)), ((185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G012082F00AtanPositive : QI := ⟨((59299886228522287791234117557332051339063849160057306935037807585205772976054824965690094002396050366083303934719649232651839275789311884548661787104820710382802109733469 : Rat) / (95462799072265625 * 2 ^ 507)), ((59299886228558791184262374716988456788422278185033748163762889437926388586234170712396960617753556132544688722566693931274432726278022591620989198362513638716626685912483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS003G012082F00AtanValue : QI := ⟨((1630090516719 : Rat) / 1099511627776), ((1630090516721 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_01b2d532f21a714f : q11EdgeS003G012082F00AtanSeries.lo = N3.frac (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fbf2cc6e2908f9bd : q11EdgeS003G012082F00AtanSeries.hi = N3.frac (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanSeries_exact : atser q11EdgeS003G012082F00AtanRatio = q11EdgeS003G012082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082F00AtanRatio q11EdgeS003G012082F00AtanDown q11EdgeS003G012082F00AtanUp q11EdgeS003G012082F00AtanH0 q11EdgeS003G012082F00AtanP6 q11EdgeS003G012082F00AtanSeries
    q11EdgeS003G012082F00AtanDown_exact q11EdgeS003G012082F00AtanUp_exact q11EdgeS003G012082F00AtanH0_exact q11EdgeS003G012082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F00AtanDown = N3.frac (48635443551) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G012082F00AtanUp = N3.frac (97270887103) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G012082F00AtanH0 = N3.frac (968344442990972866575109236495729125884708250968298357537518490898745242787100102471760871276088102138796770543137666333) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a3f4045ce498d553
  have hBridge7 : q11EdgeS003G012082F00AtanP6 = N3.frac (175159852775004994085080135542168919780512834311491425715164216949459416532801813653302307297052217952428005349784060673387337601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_73506c1320971991
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (48635443551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48635443551 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G012082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (48635443551 : Int) * (968344442990972866575109236495729125884708250968298357537518490898745242787100102471760871276088102138796770543137666333 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (47095861495011998454886379973246742954552301074072615858541995928724631512301796944751641426518760227674172700811871581360494668483 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanH0) = N3.frac (47095861495011998454886379973246742954552301074072615858541995928724631512301796944751641426518760227674172700811871581360494668483) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48635443551 : Int) * (175159852775004994085080135542168919780512834311491425715164216949459416532801813653302307297052217952428005349784060673387337601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8518977132040226093568003823472585278091779262987557185990379078140550872746478747805605451283838534924661057580948692920088905851615261151 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanP6) = N3.frac (8518977132040226093568003823472585278091779262987557185990379078140550872746478747805605451283838534924661057580948692920088905851615261151) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8518977132040226093568003823472585278091779262987557185990379078140550872746478747805605451283838534924661057580948692920088905851615261151 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8518977132040226093568003823472585278091779262987557185990379078140550872746478747805605451283838534924661057580948692920088905851615261151 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanP6) / (13 : Rat)) = N3.frac (8518977132040226093568003823472585278091779262987557185990379078140550872746478747805605451283838534924661057580948692920088905851615261151) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((47095861495011998454886379973246742954552301074072615858541995928724631512301796944751641426518760227674172700811871581360494668483 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8518977132040226093568003823472585278091779262987557185990379078140550872746478747805605451283838534924661057580948692920088905851615261151 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanH0) - ((q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanP6) / (13 : Rat))) = N3.frac (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((47095861495011998454886379973246742954552301074072615858541995928724631512301796944751641426518760227674172700811871581360494668483 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8518977132040226093568003823472585278091779262987557185990379078140550872746478747805605451283838534924661057580948692920088905851615261151 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (185040059614525193977577342392561679606544607045918919890161223584535533299655414948230405402074487855434640692955763272876123014100989383123803991546658911 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanH0) + ((q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanP6) / (13 : Rat))) = N3.frac (185040059614525193977577342392561679606544607045918919890161223584535533299655414948230405402074487855434640692955763272876123014100989383123803991546658911) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((97270887103 : Int) * 549755813888 - (48635443551 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G012082F00AtanUp - q11EdgeS003G012082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((185040059614525193977577342392561679606544607045918919890161223584535533299655414948230405402074487855434640692955763272876123014100989383123803991546658911 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanH0) + ((q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G012082F00AtanUp - q11EdgeS003G012082F00AtanDown)) = N3.frac (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G012082F00AtanSeries.lo = N3.frac (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01b2d532f21a714f
  have hBridge52 : q11EdgeS003G012082F00AtanSeries.hi = N3.frac (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbf2cc6e2908f9bd
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanH0) - ((q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanP6) / (13 : Rat))) = q11EdgeS003G012082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanH0) + ((q11EdgeS003G012082F00AtanDown * q11EdgeS003G012082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G012082F00AtanUp - q11EdgeS003G012082F00AtanDown)) = q11EdgeS003G012082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_62413bed8b2c3ca9 : q11EdgeS003G012082F00AtanShifted.lo = N3.frac (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ded738b1a8b7606 : q11EdgeS003G012082F00AtanShifted.hi = N3.frac (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanShifted_exact : atanS q11EdgeS003G012082F00AtanReduced = q11EdgeS003G012082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082F00AtanReduced q11EdgeS003G012082F00AtanRatio q11EdgeS003G012082F00AtanIndex q11EdgeS003G012082F00AtanSeries q11EdgeS003G012082F00AtanShifted
    q11EdgeS003G012082F00AtanIndex_exact q11EdgeS003G012082F00AtanRatio_exact q11EdgeS003G012082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F00AtanSeries.lo = N3.frac (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01b2d532f21a714f
  have hBridge5 : q11EdgeS003G012082F00AtanSeries.hi = N3.frac (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fbf2cc6e2908f9bd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G012082F00AtanSeries.lo) = N3.frac (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G012082F00AtanSeries.hi) = N3.frac (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G012082F00AtanShifted.lo = N3.frac (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62413bed8b2c3ca9
  have hBridge17 : q11EdgeS003G012082F00AtanShifted.hi = N3.frac (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ded738b1a8b7606
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G012082F00AtanSeries.lo) = q11EdgeS003G012082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G012082F00AtanSeries.hi) = q11EdgeS003G012082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G012082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_175a1f6112afcf75 : q11EdgeS003G012082F00AtanPositive.lo = N3.frac (59299886228522287791234117557332051339063849160057306935037807585205772976054824965690094002396050366083303934719649232651839275789311884548661787104820710382802109733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d3a0d107a856b0c : q11EdgeS003G012082F00AtanPositive.hi = N3.frac (59299886228558791184262374716988456788422278185033748163762889437926388586234170712396960617753556132544688722566693931274432726278022591620989198362513638716626685912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G012082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082F00AtanPositive_exact : atanP q11EdgeS003G012082F00AtanMagnitude = q11EdgeS003G012082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082F00AtanMagnitude q11EdgeS003G012082F00AtanReduced q11EdgeS003G012082F00AtanShifted q11EdgeS003G012082F00AtanPositive
    q11EdgeS003G012082F00AtanReduced_exact q11EdgeS003G012082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F00AtanMagnitude = N3.frac (14554116511771482679221) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (1 : Int) * 1287564213350000000000 < (14554116511771482679221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13266552298421482679220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082F00AtanShifted.lo = N3.frac (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_62413bed8b2c3ca9
  have hBridge24 : q11EdgeS003G012082F00AtanShifted.hi = N3.frac (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6ded738b1a8b7606
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (185040059616432463447100235595450460628897487583061465508329946803535787277063250098717823240050822333685712142620672182820292953992556414163212910975123551 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59299886228522287791234117557332051339063849160057306935037807585205772976054824965690094002396050366083303934719649232651839275789311884548661787104820710382802109733469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082F00AtanShifted.hi) = N3.frac (59299886228522287791234117557332051339063849160057306935037807585205772976054824965690094002396050366083303934719649232651839275789311884548661787104820710382802109733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (185040059614518634365185671418469632243600533155254789220128723165502320707765246724058390613438677539237152137283871283861785683607440914666298247795572641 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59299886228558791184262374716988456788422278185033748163762889437926388586234170712396960617753556132544688722566693931274432726278022591620989198362513638716626685912483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082F00AtanShifted.lo) = N3.frac (59299886228558791184262374716988456788422278185033748163762889437926388586234170712396960617753556132544688722566693931274432726278022591620989198362513638716626685912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082F00AtanPositive.lo = N3.frac (59299886228522287791234117557332051339063849160057306935037807585205772976054824965690094002396050366083303934719649232651839275789311884548661787104820710382802109733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_175a1f6112afcf75
  have hBridge46 : q11EdgeS003G012082F00AtanPositive.hi = N3.frac (59299886228558791184262374716988456788422278185033748163762889437926388586234170712396960617753556132544688722566693931274432726278022591620989198362513638716626685912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d3a0d107a856b0c
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59299886228522287791234117557332051339063849160057306935037807585205772976054824965690094002396050366083303934719649232651839275789311884548661787104820710382802109733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59299886228522287791234117557332051339063849160057306935037807585205772976054824965690094002396050366083303934719649232651839275789311884548661787104820710382802109733469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082F00AtanShifted.hi) = q11EdgeS003G012082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59299886228558791184262374716988456788422278185033748163762889437926388586234170712396960617753556132544688722566693931274432726278022591620989198362513638716626685912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59299886228558791184262374716988456788422278185033748163762889437926388586234170712396960617753556132544688722566693931274432726278022591620989198362513638716626685912483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082F00AtanShifted.lo) = q11EdgeS003G012082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082F00AtanValue_exact : atanI q11EdgeS003G012082F00AtanArgument = q11EdgeS003G012082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082F00AtanArgument q11EdgeS003G012082F00AtanMagnitude q11EdgeS003G012082F00AtanPositive q11EdgeS003G012082F00AtanValue
    q11EdgeS003G012082F00AtanMagnitude_exact q11EdgeS003G012082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F00AtanArgument = N3.frac (14554116511771482679221) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (0 : Int) * 1287564213350000000000 ≤ (14554116511771482679221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14554116511771482679221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082F00AtanPositive.lo = N3.frac (59299886228522287791234117557332051339063849160057306935037807585205772976054824965690094002396050366083303934719649232651839275789311884548661787104820710382802109733469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_175a1f6112afcf75
  have hBridge10 : q11EdgeS003G012082F00AtanPositive.hi = N3.frac (59299886228558791184262374716988456788422278185033748163762889437926388586234170712396960617753556132544688722566693931274432726278022591620989198362513638716626685912483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d3a0d107a856b0c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1630090516719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59299886228522287791234117557332051339063849160057306935037807585205772976054824965690094002396050366083303934719649232651839275789311884548661787104820710382802109733469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21041117181600698195824435197174640554891851880846101279166484704702264954520275243923535479933468298088932797895484424278566431967484142491436853868211749133473697234944 rfl
  have hInt13 : (59299886228522287791234117557332051339063849160057306935037807585205772976054824965690094002396050366083303934719649232651839275789311884548661787104820710382802109733469 : Int) * 1099511627776 < ((1630090516719 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18957222643888047066421693788719240687403786401491641082561721587585698060629617693553922557398441629987697705176874353556229390816100799480997913184588250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS003G012082F00AtanPositive.lo) = N3.frac (1630090516719) 1099511627776 := root129_rdn_cert (1630090516719 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1630090516721 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59299886228558791184262374716988456788422278185033748163762889437926388586234170712396960617753556132544688722566693931274432726278022591620989198362513638716626685912483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21178682443958072511718978700403791430607669045620636001120242113502219195739486074688922903865253902800841388382195483962542853838526517289141121502983023354471207927807 rfl
  have hInt17 : (59299886228558791184262374716988456788422278185033748163762889437926388586234170712396960617753556132544688722566693931274432726278022591620989198362513638716626685912483 : Int) * 1099511627776 ≤ (1630090516721 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18819657381530672750527150285490089811687969236717106360607964178785743819410406862788535133466656025275789114690163293872252968945058424683293645549816976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS003G012082F00AtanPositive.hi) = N3.frac (1630090516721) 1099511627776 := root129_rup_cert (1630090516721 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082F00AtanValue.lo = N3.frac (1630090516719) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G012082F00AtanValue.hi = N3.frac (1630090516721) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1630090516719 : Int) * 1099511627776 = (1630090516719 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082F00AtanPositive.lo) = q11EdgeS003G012082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1630090516721 : Int) * 1099511627776 = (1630090516721 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082F00AtanPositive.hi) = q11EdgeS003G012082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082F00 : EV := ⟨⟨((603425372311 : Rat) / 1099511627776), ((603425372315 : Rat) / 1099511627776)⟩, ⟨((582613628301 : Rat) / 549755813888), ((1165227256603 : Rat) / 1099511627776)⟩, ⟨((1630090516719 : Rat) / 1099511627776), ((1630090516721 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G012082F00AtU_exact : edge q11EdgeS003G012082F00U q11EdgeS003G012082Y = q11EdgeS003G012082F00 := by
  refine q11Edge082_exact q11EdgeS003G012082F00U q11EdgeS003G012082Y q11EdgeS003G012082F00LogArgument q11EdgeS003G012082F00AtanArgument q11EdgeS003G012082F00LogValue q11EdgeS003G012082F00AtanValue q11EdgeS003G012082F00
    q11EdgeS003G012082F00LogArgument_exact q11EdgeS003G012082F00AtanArgument_exact q11EdgeS003G012082F00LogValue_exact q11EdgeS003G012082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082F00U = N3.frac (14554116511771482679221) (5063226162868732645000) := rfl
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
  have hInt18 : (0 : Int) * 5063226162868732645000 ≤ (14554116511771482679221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14554116511771482679221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082F00LogValue.lo = N3.frac (582613628301) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G012082F00LogValue.hi = N3.frac (1165227256603) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (582613628301 : Int) * (549755813888 : Int) = (582613628301 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.lo) = N3.frac (582613628301) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1165227256603 : Int) * (1099511627776 : Int) = (1165227256603 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.hi) = N3.frac (1165227256603) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082F00AtanValue.lo = N3.frac (1630090516719) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G012082F00AtanValue.hi = N3.frac (1630090516721) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((582613628301 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (32857814413 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.lo) - (1 : Rat)) = N3.frac (32857814413) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2783538020066915360159049973760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14554116511771482679221 : Int) * (32857814413 : Int) * (2783538020066915360159049973760000 : Int) = (478216459288966307739687629412273 : Int) * 5063226162868732645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.lo) - (1 : Rat))) = N3.frac (478216459288966307739687629412273) (2783538020066915360159049973760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (1630090516719 : Int) * (8698556312709110500497031168 : Int) = (3279447209138428528122890625 : Int) * 1012645232573746529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082F00AtanValue.lo) = N3.frac (3279447209138428528122890625) (8698556312709110500497031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2783538020066915360159049973760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2783538020066915360159049973760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((478216459288966307739687629412273 : Int) * 8698556312709110500497031168 + (3279447209138428528122890625 : Int) * 2783538020066915360159049973760000) * (2783538020066915360159049973760000 : Int) = (1527639566213263436739012629412273 : Int) * 2783538020066915360159049973760000 * 8698556312709110500497031168 := rfl
  have hBridge57 : ((q11EdgeS003G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F00AtanValue.lo)) = N3.frac (1527639566213263436739012629412273) (2783538020066915360159049973760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1165227256603 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (65715628827 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.hi) - (1 : Rat)) = N3.frac (65715628827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14554116511771482679221 : Int) * (65715628827 : Int) * (5567076040133830720318099947520000 : Int) = (956432918592486731991146741503767 : Int) * 5063226162868732645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.hi) - (1 : Rat))) = N3.frac (956432918592486731991146741503767) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (1630090516721 : Int) * (8698556312709110500497031168 : Int) = (3279447209142452166289609375 : Int) * 1012645232573746529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082F00AtanValue.hi) = N3.frac (3279447209142452166289609375) (8698556312709110500497031168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8698556312709110500497031168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((956432918592486731991146741503767 : Int) * 8698556312709110500497031168 + (3279447209142452166289609375 : Int) * 5567076040133830720318099947520000) * (5567076040133830720318099947520000 : Int) = (3055279132443656118416496741503767 : Int) * 5567076040133830720318099947520000 * 8698556312709110500497031168 := rfl
  have hBridge77 : ((q11EdgeS003G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F00AtanValue.hi)) = N3.frac (3055279132443656118416496741503767) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2783538020066915360159049973760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (603425372311 : Int) * 2783538020066915360159049973760000 ≤ (1527639566213263436739012629412273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1465623352716390855927359862734848 rfl
  have hInt80 : (1527639566213263436739012629412273 : Int) * 1099511627776 < ((603425372311 : Int)+1) * 2783538020066915360159049973760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1317914667350524504231690111025151 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F00AtanValue.lo))) = N3.frac (603425372311) 1099511627776 := root129_rdn_cert (603425372311 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5567076040133830720318099947520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((603425372315 : Int)-1) * 5567076040133830720318099947520000 < (3055279132443656118416496741503767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5063822569903878436886891244552191 rfl
  have hInt84 : (3055279132443656118416496741503767 : Int) * 1099511627776 ≤ (603425372315 : Int) * 5567076040133830720318099947520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503253470229952283431208702967808 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F00AtanValue.hi))) = N3.frac (603425372315) 1099511627776 := root129_rup_cert (603425372315 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082F00.g.lo = N3.frac (603425372311) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (603425372311 : Int) * 1099511627776 = (603425372311 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F00AtanValue.lo))) = q11EdgeS003G012082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082F00.g.hi = N3.frac (603425372315) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (603425372315 : Int) * 1099511627776 = (603425372315 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082F00AtanValue.hi))) = q11EdgeS003G012082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082F00.l.lo = N3.frac (582613628301) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (582613628301 : Int) * 549755813888 = (582613628301 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.lo) = q11EdgeS003G012082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082F00.l.hi = N3.frac (1165227256603) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1165227256603 : Int) * 1099511627776 = (1165227256603 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082F00LogValue.hi) = q11EdgeS003G012082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082F00.a.lo = N3.frac (1630090516719) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1630090516719 : Int) * 1099511627776 = (1630090516719 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G012082F00AtanValue.lo = q11EdgeS003G012082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082F00.a.hi = N3.frac (1630090516721) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1630090516721 : Int) * 1099511627776 = (1630090516721 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G012082F00AtanValue.hi = q11EdgeS003G012082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082F00_exact : edge (q11EdgeS003G012082X + frequencyEdge 0) q11EdgeS003G012082Y = q11EdgeS003G012082F00 := by
  rw [q11EdgeS003G012082F00U_exact]
  exact q11EdgeS003G012082F00AtU_exact

end Li2Lean.P0.Q11Data
end
