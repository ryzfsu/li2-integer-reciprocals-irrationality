/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G025.Coordinates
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
def q11EdgeS003G025082F02U : Rat := ((24824395050138119208461 : Rat) / 5124434015719686445000)
def q11EdgeS003G025082F02LogArgument : Rat := ((619513311714499992520799909951845893173988521 : Rat) / 26259823981464991623302801929116738025000000)
def q11EdgeS003G025082F02AtanArgument : Rat := ((24824395050138119208461 : Rat) / 1806300669650000000000)
theorem q11EdgeS003G025082F02U_exact : q11EdgeS003G025082X + frequencyEdge 2 = q11EdgeS003G025082F02U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 2 + (5 : Int) * 5124434015719686445000) * (5124434015719686445000 : Int) = (24824395050138119208461 : Int) * 5124434015719686445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G025082X + frequencyEdge 2) = N3.frac (24824395050138119208461) (5124434015719686445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082F02U = N3.frac (24824395050138119208461) (5124434015719686445000) := rfl
  have hInt9 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24824395050138119208461 : Int) * 5124434015719686445000 = (24824395050138119208461 : Int) * 5124434015719686445000 := rfl
  have hBridge12 : (q11EdgeS003G025082X + frequencyEdge 2) = q11EdgeS003G025082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082F02LogArgument_exact : q11EdgeS003G025082F02U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082F02LogArgument := by
  have hBridge1 : q11EdgeS003G025082F02U = N3.frac (24824395050138119208461) (5124434015719686445000) := rfl
  have hInt2 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24824395050138119208461 : Int) * (24824395050138119208461 : Int) * (26259823981464991623302801929116738025000000 : Int) = (616250589605321954089677409951845893173988521 : Int) * 5124434015719686445000 * 5124434015719686445000 := rfl
  have hBridge6 : (q11EdgeS003G025082F02U * q11EdgeS003G025082F02U) = N3.frac (616250589605321954089677409951845893173988521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02U ^ 2) = (q11EdgeS003G025082F02U * q11EdgeS003G025082F02U) := pow_two q11EdgeS003G025082F02U
  have hBridge8 : (q11EdgeS003G025082F02U ^ 2) = N3.frac (616250589605321954089677409951845893173988521) (26259823981464991623302801929116738025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt10 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (361260133930000000 : Int) * (361260133930000000 : Int) * (1050392959258599664932112077164669521 : Int) = (130508884367121537244900000000000000 : Int) * 1024886803143937289 * 1024886803143937289 := rfl
  have hBridge14 : (q11EdgeS003G025082Y * q11EdgeS003G025082Y) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G025082Y ^ 2) = (q11EdgeS003G025082Y * q11EdgeS003G025082Y) := pow_two q11EdgeS003G025082Y
  have hBridge16 : (q11EdgeS003G025082Y ^ 2) = N3.frac (130508884367121537244900000000000000) (1050392959258599664932112077164669521) := hBridge15.trans hBridge14
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050392959258599664932112077164669521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((616250589605321954089677409951845893173988521 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 26259823981464991623302801929116738025000000) * (26259823981464991623302801929116738025000000 : Int) = (619513311714499992520799909951845893173988521 : Int) * 26259823981464991623302801929116738025000000 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082F02U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (619513311714499992520799909951845893173988521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082F02LogArgument = N3.frac (619513311714499992520799909951845893173988521) (26259823981464991623302801929116738025000000) := rfl
  have hInt23 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (619513311714499992520799909951845893173988521 : Int) * 26259823981464991623302801929116738025000000 = (619513311714499992520799909951845893173988521 : Int) * 26259823981464991623302801929116738025000000 := rfl
  have hBridge26 : ((q11EdgeS003G025082F02U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082F02AtanArgument_exact : q11EdgeS003G025082F02U / q11EdgeS003G025082Y = q11EdgeS003G025082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G025082F02U = N3.frac (24824395050138119208461) (5124434015719686445000) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24824395050138119208461 : Int) * 1024886803143937289 * (1806300669650000000000 : Int) = (24824395050138119208461 : Int) * 5124434015719686445000 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082F02U / q11EdgeS003G025082Y) = N3.frac (24824395050138119208461) (1806300669650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082F02AtanArgument = N3.frac (24824395050138119208461) (1806300669650000000000) := rfl
  have hInt10 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24824395050138119208461 : Int) * 1806300669650000000000 = (24824395050138119208461 : Int) * 1806300669650000000000 := rfl
  have hBridge13 : (q11EdgeS003G025082F02U / q11EdgeS003G025082Y) = q11EdgeS003G025082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082F02LogK : Int := 5
def q11EdgeS003G025082F02LogDown : Rat := ((810603883751 : Rat) / 1099511627776)
def q11EdgeS003G025082F02LogUp : Rat := ((101325485469 : Rat) / 137438953472)
def q11EdgeS003G025082F02LogY : Rat := ((-288907744025 : Rat) / 1910115511527)
theorem q11EdgeS003G025082F02LogK_exact : logRed q11EdgeS003G025082F02LogArgument = q11EdgeS003G025082F02LogK := by
  have hBridge1 : q11EdgeS003G025082F02LogArgument = N3.frac (619513311714499992520799909951845893173988521) (26259823981464991623302801929116738025000000) := rfl
  have hInt2 : (26259823981464991623302801929116738025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10558555445000405317330211140012093965446119 : Int) * 619513311714499992520799909951845893173988521 + (249094040206451018208515176031414609385773214 : Int) * 26259823981464991623302801929116738025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082F02LogArgument.num = (619513311714499992520799909951845893173988521 : Int) ∧ q11EdgeS003G025082F02LogArgument.den = (26259823981464991623302801929116738025000000 : Nat) := N3.canonical hInt2 (-10558555445000405317330211140012093965446119) (249094040206451018208515176031414609385773214) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 619513311714499992520799909951845893173988521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (619513311714499992520799909951845893173988521 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 619513311714499992520799909951845893173988521 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26259823981464991623302801929116738025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26259823981464991623302801929116738025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26259823981464991623302801929116738025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (420157183703439865972844830865867808400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (619513311714499992520799909951845893173988521 : Int) * 1 * (420157183703439865972844830865867808400000000 : Int) = (619513311714499992520799909951845893173988521 : Int) * 26259823981464991623302801929116738025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082F02LogArgument / pow2z (4 : Int)) = N3.frac (619513311714499992520799909951845893173988521) (420157183703439865972844830865867808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (420157183703439865972844830865867808400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420157183703439865972844830865867808399999999 rfl
  have hInt41 : (4 : Int) * 420157183703439865972844830865867808400000000 < (619513311714499992520799909951845893173988521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177911200329740513671020406392066445921965562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G025082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G025082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 619513311714499992520799909951845893173988521 : Int) - (Nat.log2 26259823981464991623302801929116738025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G025082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G025082F02LogDown_exact : rdn (q11EdgeS003G025082F02LogArgument / pow2z q11EdgeS003G025082F02LogK) = q11EdgeS003G025082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G025082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G025082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F02LogArgument = N3.frac (619513311714499992520799909951845893173988521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840314367406879731945689661731735616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (619513311714499992520799909951845893173988521 : Int) * 1 * (840314367406879731945689661731735616800000000 : Int) = (619513311714499992520799909951845893173988521 : Int) * 26259823981464991623302801929116738025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F02LogArgument / pow2z q11EdgeS003G025082F02LogK) = N3.frac (619513311714499992520799909951845893173988521) (840314367406879731945689661731735616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (840314367406879731945689661731735616800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (810603883751 : Int) * 840314367406879731945689661731735616800000000 ≤ (619513311714499992520799909951845893173988521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328934606742670924833968511619243290248759296 rfl
  have hInt18 : (619513311714499992520799909951845893173988521 : Int) * 1099511627776 < ((810603883751 : Int)+1) * 840314367406879731945689661731735616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511379760664208807111721150112492326551240703 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082F02LogArgument / pow2z q11EdgeS003G025082F02LogK)) = N3.frac (810603883751) 1099511627776 := root129_rdn_cert (810603883751 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082F02LogDown = N3.frac (810603883751) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (810603883751 : Int) * 1099511627776 = (810603883751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082F02LogArgument / pow2z q11EdgeS003G025082F02LogK)) = q11EdgeS003G025082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082F02LogUp_exact : rup (q11EdgeS003G025082F02LogArgument / pow2z q11EdgeS003G025082F02LogK) = q11EdgeS003G025082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G025082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G025082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F02LogArgument = N3.frac (619513311714499992520799909951845893173988521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840314367406879731945689661731735616800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (619513311714499992520799909951845893173988521 : Int) * 1 * (840314367406879731945689661731735616800000000 : Int) = (619513311714499992520799909951845893173988521 : Int) * 26259823981464991623302801929116738025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F02LogArgument / pow2z q11EdgeS003G025082F02LogK) = N3.frac (619513311714499992520799909951845893173988521) (840314367406879731945689661731735616800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (840314367406879731945689661731735616800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((810603883752 : Int)-1) * 840314367406879731945689661731735616800000000 < (619513311714499992520799909951845893173988521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328934606742670924833968511619243290248759295 rfl
  have hInt18 : (619513311714499992520799909951845893173988521 : Int) * 1099511627776 ≤ (810603883752 : Int) * 840314367406879731945689661731735616800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511379760664208807111721150112492326551240704 rfl
  have hBridge19 : (rup (q11EdgeS003G025082F02LogArgument / pow2z q11EdgeS003G025082F02LogK)) = N3.frac (810603883752) 1099511627776 := root129_rup_cert (810603883752 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082F02LogUp = N3.frac (101325485469) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (810603883752 : Int) * 137438953472 = (101325485469 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082F02LogArgument / pow2z q11EdgeS003G025082F02LogK)) = q11EdgeS003G025082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082F02LogY_exact : logCoordinate q11EdgeS003G025082F02LogDown = q11EdgeS003G025082F02LogY := by
  have hBridge1 : q11EdgeS003G025082F02LogDown = N3.frac (810603883751) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((810603883751 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-288907744025 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082F02LogDown - (1 : Rat)) = N3.frac (-288907744025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((810603883751 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1910115511527 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082F02LogDown + (1 : Rat)) = N3.frac (1910115511527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-288907744025 : Int) * 1099511627776 * (1910115511527 : Int) = (-288907744025 : Int) * 1099511627776 * (1910115511527 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082F02LogDown - (1 : Rat)) / (q11EdgeS003G025082F02LogDown + (1 : Rat))) = N3.frac (-288907744025) (1910115511527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082F02LogDown = ((q11EdgeS003G025082F02LogDown - (1 : Rat)) / (q11EdgeS003G025082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082F02LogDown = N3.frac (-288907744025) (1910115511527) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt23 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-288907744025 : Int) * 1910115511527 = (-288907744025 : Int) * 1910115511527 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082F02LogDown = q11EdgeS003G025082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082F02LogH0 : Rat := ((1858096900755212206489945148183415893690047281591048172535953660536349770890323313093465030109902265278286070371522365047124 : Rat) / 1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999)
def q11EdgeS003G025082F02LogH1 : Rat := ((170805264079594414745052230871258921493598078253318379052310855053386867763666888456785339707358877 : Rat) / 505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631)
def q11EdgeS003G025082F02LogH2 : Rat := ((140815552394101073305507551945219687007789290552576317763370224194859314464 : Rat) / 692555772758748204513696574212809550554196445902554941038731390169990744195)
def q11EdgeS003G025082F02LogH3 : Rat := ((5521652731988232912578570033437744488734458513013 : Rat) / 37963433712609117298748510687997919071753716133591)
def q11EdgeS003G025082F02LogH4 : Rat := ((504755100026606368856724 : Rat) / 4459328215681842396509891)
def q11EdgeS003G025082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082F02LogP1 : Rat := ((83467684557614923200625 : Rat) / 3648541267376052869871729)
def q11EdgeS003G025082F02LogP2 : Rat := ((6966854365409508717722474781038916894000390625 : Rat) / 13311853379746054117742984267220049544640913449441)
def q11EdgeS003G025082F02LogP3 : Rat := ((581507202530843366163866948882654703902215107361422182188125244140625 : Rat) / 48568846401262861095765733775963267181722867634724632228690253336596753489)
def q11EdgeS003G025082F02LogP4 : Rat := ((48537059748825528420308449963657500326495902852873337084626935636061293889823437652587890625 : Rat) / 177205440403856443697944214688875373567154627923958614541776106314177399250490688259482361263212481)
def q11EdgeS003G025082F02LogP5 : Rat := ((4051275992469077421544818866729105323540469463508603923928809018614109534058466887418971593802987060642242431640625 : Rat) / 646541362117017995196565406030831631423873394690487445677570706843080052555133515858210822176426941511629243938276941849649)
def q11EdgeS003G025082F02LogP6 : Rat := ((338150626595247285398218165290244447865520278374221406417158042657506973164608915590583912793183515539846611332315912170469760894775390625 : Rat) / 2358932840749464373171158046443302501397686951798371110295666401663012908923694646569121175947063612247631094242190878557284638053459893334633673121)
theorem q11EdgeS003G025082F02LogH6_exact : hsum (q11EdgeS003G025082F02LogY ^ 2) 6 0 = q11EdgeS003G025082F02LogH6 := by
  have hBridge1 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt2 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge6 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge8 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082F02LogH5_exact : hsum (q11EdgeS003G025082F02LogY ^ 2) 5 1 = q11EdgeS003G025082F02LogH5 := by
  have hBridge1 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt2 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge6 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge8 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83467684557614923200625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3648541267376052869871729 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH6)) = q11EdgeS003G025082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F02LogY ^ 2) 5 0 q11EdgeS003G025082F02LogH6 q11EdgeS003G025082F02LogH5 q11EdgeS003G025082F02LogH6_exact hBridge32
theorem q11EdgeS003G025082F02LogH4_exact : hsum (q11EdgeS003G025082F02LogY ^ 2) 4 2 = q11EdgeS003G025082F02LogH4 := by
  have hBridge1 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt2 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge6 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge8 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F02LogH4 = N3.frac (504755100026606368856724) (4459328215681842396509891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40133953941136581568589019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83467684557614923200625 : Int) * (1 : Int) * (40133953941136581568589019 : Int) = (83467684557614923200625 : Int) * 3648541267376052869871729 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH5) = N3.frac (83467684557614923200625) (40133953941136581568589019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40133953941136581568589019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4459328215681842396509891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40133953941136581568589019 + (83467684557614923200625 : Int) * 9) * (4459328215681842396509891 : Int) = (504755100026606368856724 : Int) * 9 * 40133953941136581568589019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH5)) = N3.frac (504755100026606368856724) (4459328215681842396509891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4459328215681842396509891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4459328215681842396509891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (504755100026606368856724 : Int) * 4459328215681842396509891 = (504755100026606368856724 : Int) * 4459328215681842396509891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH5)) = q11EdgeS003G025082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F02LogY ^ 2) 4 1 q11EdgeS003G025082F02LogH5 q11EdgeS003G025082F02LogH4 q11EdgeS003G025082F02LogH5_exact hBridge32
theorem q11EdgeS003G025082F02LogH3_exact : hsum (q11EdgeS003G025082F02LogY ^ 2) 3 3 = q11EdgeS003G025082F02LogH3 := by
  have hBridge1 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt2 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge6 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge8 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F02LogH3 = N3.frac (5521652731988232912578570033437744488734458513013) (37963433712609117298748510687997919071753716133591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F02LogH4 = N3.frac (504755100026606368856724) (4459328215681842396509891) := rfl
  have hInt19 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4459328215681842396509891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5423347673229873899821215812571131295964816590513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83467684557614923200625 : Int) * (504755100026606368856724 : Int) * (5423347673229873899821215812571131295964816590513 : Int) = (14043579822622716108193460123801884681377417500 : Int) * 3648541267376052869871729 * 4459328215681842396509891 := rfl
  have hBridge23 : ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH4) = N3.frac (14043579822622716108193460123801884681377417500) (5423347673229873899821215812571131295964816590513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5423347673229873899821215812571131295964816590513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37963433712609117298748510687997919071753716133591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5423347673229873899821215812571131295964816590513 + (14043579822622716108193460123801884681377417500 : Int) * 7) * (37963433712609117298748510687997919071753716133591 : Int) = (5521652731988232912578570033437744488734458513013 : Int) * 7 * 5423347673229873899821215812571131295964816590513 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH4)) = N3.frac (5521652731988232912578570033437744488734458513013) (37963433712609117298748510687997919071753716133591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37963433712609117298748510687997919071753716133591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37963433712609117298748510687997919071753716133591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5521652731988232912578570033437744488734458513013 : Int) * 37963433712609117298748510687997919071753716133591 = (5521652731988232912578570033437744488734458513013 : Int) * 37963433712609117298748510687997919071753716133591 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH4)) = q11EdgeS003G025082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F02LogY ^ 2) 3 2 q11EdgeS003G025082F02LogH4 q11EdgeS003G025082F02LogH3 q11EdgeS003G025082F02LogH4_exact hBridge32
theorem q11EdgeS003G025082F02LogH2_exact : hsum (q11EdgeS003G025082F02LogY ^ 2) 2 4 = q11EdgeS003G025082F02LogH2 := by
  have hBridge1 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt2 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge6 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge8 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F02LogH2 = N3.frac (140815552394101073305507551945219687007789290552576317763370224194859314464) (692555772758748204513696574212809550554196445902554941038731390169990744195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F02LogH3 = N3.frac (5521652731988232912578570033437744488734458513013) (37963433712609117298748510687997919071753716133591) := rfl
  have hInt19 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37963433712609117298748510687997919071753716133591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138511154551749640902739314842561910110839289180510988207746278033998148839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83467684557614923200625 : Int) * (5521652731988232912578570033437744488734458513013 : Int) * (138511154551749640902739314842561910110839289180510988207746278033998148839 : Int) = (460879568470286480553647420531555379390000274413065911124789232172233125 : Int) * 3648541267376052869871729 * 37963433712609117298748510687997919071753716133591 := rfl
  have hBridge23 : ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH3) = N3.frac (460879568470286480553647420531555379390000274413065911124789232172233125) (138511154551749640902739314842561910110839289180510988207746278033998148839) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138511154551749640902739314842561910110839289180510988207746278033998148839 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (692555772758748204513696574212809550554196445902554941038731390169990744195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 138511154551749640902739314842561910110839289180510988207746278033998148839 + (460879568470286480553647420531555379390000274413065911124789232172233125 : Int) * 5) * (692555772758748204513696574212809550554196445902554941038731390169990744195 : Int) = (140815552394101073305507551945219687007789290552576317763370224194859314464 : Int) * 5 * 138511154551749640902739314842561910110839289180510988207746278033998148839 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH3)) = N3.frac (140815552394101073305507551945219687007789290552576317763370224194859314464) (692555772758748204513696574212809550554196445902554941038731390169990744195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (692555772758748204513696574212809550554196445902554941038731390169990744195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (692555772758748204513696574212809550554196445902554941038731390169990744195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140815552394101073305507551945219687007789290552576317763370224194859314464 : Int) * 692555772758748204513696574212809550554196445902554941038731390169990744195 = (140815552394101073305507551945219687007789290552576317763370224194859314464 : Int) * 692555772758748204513696574212809550554196445902554941038731390169990744195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH3)) = q11EdgeS003G025082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F02LogY ^ 2) 2 3 q11EdgeS003G025082F02LogH3 q11EdgeS003G025082F02LogH2 q11EdgeS003G025082F02LogH3_exact hBridge32
theorem q11EdgeS003G025082F02LogH1_exact : hsum (q11EdgeS003G025082F02LogY ^ 2) 1 5 = q11EdgeS003G025082F02LogH1 := by
  have hBridge1 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt2 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge6 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge8 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F02LogH1 = N3.frac (170805264079594414745052230871258921493598078253318379052310855053386867763666888456785339707358877) (505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F02LogH2 = N3.frac (140815552394101073305507551945219687007789290552576317763370224194859314464) (692555772758748204513696574212809550554196445902554941038731390169990744195) := rfl
  have hInt19 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (692555772758748204513696574212809550554196445902554941038731390169990744195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83467684557614923200625 : Int) * (140815552394101073305507551945219687007789290552576317763370224194859314464 : Int) * (505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631 : Int) = (2350709621607425056883039129982331806302938128073770166918753989292303044064629247153959247268000 : Int) * 3648541267376052869871729 * 692555772758748204513696574212809550554196445902554941038731390169990744195 := rfl
  have hBridge23 : ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH2) = N3.frac (2350709621607425056883039129982331806302938128073770166918753989292303044064629247153959247268000) (505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631 + (2350709621607425056883039129982331806302938128073770166918753989292303044064629247153959247268000 : Int) * 3) * (505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631 : Int) = (170805264079594414745052230871258921493598078253318379052310855053386867763666888456785339707358877 : Int) * 3 * 505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH2)) = N3.frac (170805264079594414745052230871258921493598078253318379052310855053386867763666888456785339707358877) (505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170805264079594414745052230871258921493598078253318379052310855053386867763666888456785339707358877 : Int) * 505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631 = (170805264079594414745052230871258921493598078253318379052310855053386867763666888456785339707358877 : Int) * 505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH2)) = q11EdgeS003G025082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F02LogY ^ 2) 1 4 q11EdgeS003G025082F02LogH2 q11EdgeS003G025082F02LogH1 q11EdgeS003G025082F02LogH2_exact hBridge32
theorem q11EdgeS003G025082F02LogH0_exact : hsum (q11EdgeS003G025082F02LogY ^ 2) 0 6 = q11EdgeS003G025082F02LogH0 := by
  have hBridge1 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt2 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge6 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge8 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F02LogH0 = N3.frac (1858096900755212206489945148183415893690047281591048172535953660536349770890323313093465030109902265278286070371522365047124) (1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F02LogH1 = N3.frac (170805264079594414745052230871258921493598078253318379052310855053386867763666888456785339707358877) (505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631) := rfl
  have hInt19 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (83467684557614923200625 : Int) * (170805264079594414745052230871258921493598078253318379052310855053386867763666888456785339707358877 : Int) * (1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999 : Int) = (14256719902975701670110471725118278147889822658917308936955718798677028418275878979308240940092098745121189510510345698125 : Int) * 3648541267376052869871729 * 505363663373960969064507575223829769061885420375733826656176303192283694158806777628894141380272631 := rfl
  have hBridge23 : ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH1) = N3.frac (14256719902975701670110471725118278147889822658917308936955718798677028418275878979308240940092098745121189510510345698125) (1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999 + (14256719902975701670110471725118278147889822658917308936955718798677028418275878979308240940092098745121189510510345698125 : Int) * 1) * (1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999 : Int) = (1858096900755212206489945148183415893690047281591048172535953660536349770890323313093465030109902265278286070371522365047124 : Int) * 1 * 1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH1)) = N3.frac (1858096900755212206489945148183415893690047281591048172535953660536349770890323313093465030109902265278286070371522365047124) (1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1858096900755212206489945148183415893690047281591048172535953660536349770890323313093465030109902265278286070371522365047124 : Int) * 1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999 = (1858096900755212206489945148183415893690047281591048172535953660536349770890323313093465030109902265278286070371522365047124 : Int) * 1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082F02LogY ^ 2) * q11EdgeS003G025082F02LogH1)) = q11EdgeS003G025082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F02LogY ^ 2) 0 5 q11EdgeS003G025082F02LogH1 q11EdgeS003G025082F02LogH0 q11EdgeS003G025082F02LogH1_exact hBridge32
theorem q11EdgeS003G025082F02LogP0_exact : (q11EdgeS003G025082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082F02LogP0 := by
  have hBridge1 : q11EdgeS003G025082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082F02LogP1_exact : (q11EdgeS003G025082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082F02LogP1 := by
  have hBridge1 : q11EdgeS003G025082F02LogP1 = N3.frac (83467684557614923200625) (3648541267376052869871729) := rfl
  have hBridge2 : q11EdgeS003G025082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt4 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge8 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge10 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (83467684557614923200625 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1 * 3648541267376052869871729 := rfl
  have hBridge15 : (q11EdgeS003G025082F02LogP0 * (q11EdgeS003G025082F02LogY ^ 2)) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83467684557614923200625 : Int) * 3648541267376052869871729 = (83467684557614923200625 : Int) * 3648541267376052869871729 := rfl
  have hBridge19 : (q11EdgeS003G025082F02LogP0 * (q11EdgeS003G025082F02LogY ^ 2)) = q11EdgeS003G025082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F02LogY ^ 2) 0 q11EdgeS003G025082F02LogP0 q11EdgeS003G025082F02LogP1 q11EdgeS003G025082F02LogP0_exact hBridge19
theorem q11EdgeS003G025082F02LogP2_exact : (q11EdgeS003G025082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082F02LogP2 := by
  have hBridge1 : q11EdgeS003G025082F02LogP2 = N3.frac (6966854365409508717722474781038916894000390625) (13311853379746054117742984267220049544640913449441) := rfl
  have hBridge2 : q11EdgeS003G025082F02LogP1 = N3.frac (83467684557614923200625) (3648541267376052869871729) := rfl
  have hBridge3 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt4 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge8 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge10 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge9.trans hBridge8
  have hInt11 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13311853379746054117742984267220049544640913449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (83467684557614923200625 : Int) * (83467684557614923200625 : Int) * (13311853379746054117742984267220049544640913449441 : Int) = (6966854365409508717722474781038916894000390625 : Int) * 3648541267376052869871729 * 3648541267376052869871729 := rfl
  have hBridge15 : (q11EdgeS003G025082F02LogP1 * (q11EdgeS003G025082F02LogY ^ 2)) = N3.frac (6966854365409508717722474781038916894000390625) (13311853379746054117742984267220049544640913449441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13311853379746054117742984267220049544640913449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13311853379746054117742984267220049544640913449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6966854365409508717722474781038916894000390625 : Int) * 13311853379746054117742984267220049544640913449441 = (6966854365409508717722474781038916894000390625 : Int) * 13311853379746054117742984267220049544640913449441 := rfl
  have hBridge19 : (q11EdgeS003G025082F02LogP1 * (q11EdgeS003G025082F02LogY ^ 2)) = q11EdgeS003G025082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F02LogY ^ 2) 1 q11EdgeS003G025082F02LogP1 q11EdgeS003G025082F02LogP2 q11EdgeS003G025082F02LogP1_exact hBridge19
theorem q11EdgeS003G025082F02LogP3_exact : (q11EdgeS003G025082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082F02LogP3 := by
  have hBridge1 : q11EdgeS003G025082F02LogP3 = N3.frac (581507202530843366163866948882654703902215107361422182188125244140625) (48568846401262861095765733775963267181722867634724632228690253336596753489) := rfl
  have hBridge2 : q11EdgeS003G025082F02LogP2 = N3.frac (6966854365409508717722474781038916894000390625) (13311853379746054117742984267220049544640913449441) := rfl
  have hBridge3 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt4 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge8 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge10 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge9.trans hBridge8
  have hInt11 : (13311853379746054117742984267220049544640913449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48568846401262861095765733775963267181722867634724632228690253336596753489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6966854365409508717722474781038916894000390625 : Int) * (83467684557614923200625 : Int) * (48568846401262861095765733775963267181722867634724632228690253336596753489 : Int) = (581507202530843366163866948882654703902215107361422182188125244140625 : Int) * 13311853379746054117742984267220049544640913449441 * 3648541267376052869871729 := rfl
  have hBridge15 : (q11EdgeS003G025082F02LogP2 * (q11EdgeS003G025082F02LogY ^ 2)) = N3.frac (581507202530843366163866948882654703902215107361422182188125244140625) (48568846401262861095765733775963267181722867634724632228690253336596753489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48568846401262861095765733775963267181722867634724632228690253336596753489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48568846401262861095765733775963267181722867634724632228690253336596753489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (581507202530843366163866948882654703902215107361422182188125244140625 : Int) * 48568846401262861095765733775963267181722867634724632228690253336596753489 = (581507202530843366163866948882654703902215107361422182188125244140625 : Int) * 48568846401262861095765733775963267181722867634724632228690253336596753489 := rfl
  have hBridge19 : (q11EdgeS003G025082F02LogP2 * (q11EdgeS003G025082F02LogY ^ 2)) = q11EdgeS003G025082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F02LogY ^ 2) 2 q11EdgeS003G025082F02LogP2 q11EdgeS003G025082F02LogP3 q11EdgeS003G025082F02LogP2_exact hBridge19
theorem q11EdgeS003G025082F02LogP4_exact : (q11EdgeS003G025082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082F02LogP4 := by
  have hBridge1 : q11EdgeS003G025082F02LogP4 = N3.frac (48537059748825528420308449963657500326495902852873337084626935636061293889823437652587890625) (177205440403856443697944214688875373567154627923958614541776106314177399250490688259482361263212481) := rfl
  have hBridge2 : q11EdgeS003G025082F02LogP3 = N3.frac (581507202530843366163866948882654703902215107361422182188125244140625) (48568846401262861095765733775963267181722867634724632228690253336596753489) := rfl
  have hBridge3 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt4 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge8 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge10 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge9.trans hBridge8
  have hInt11 : (48568846401262861095765733775963267181722867634724632228690253336596753489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177205440403856443697944214688875373567154627923958614541776106314177399250490688259482361263212481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (581507202530843366163866948882654703902215107361422182188125244140625 : Int) * (83467684557614923200625 : Int) * (177205440403856443697944214688875373567154627923958614541776106314177399250490688259482361263212481 : Int) = (48537059748825528420308449963657500326495902852873337084626935636061293889823437652587890625 : Int) * 48568846401262861095765733775963267181722867634724632228690253336596753489 * 3648541267376052869871729 := rfl
  have hBridge15 : (q11EdgeS003G025082F02LogP3 * (q11EdgeS003G025082F02LogY ^ 2)) = N3.frac (48537059748825528420308449963657500326495902852873337084626935636061293889823437652587890625) (177205440403856443697944214688875373567154627923958614541776106314177399250490688259482361263212481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177205440403856443697944214688875373567154627923958614541776106314177399250490688259482361263212481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177205440403856443697944214688875373567154627923958614541776106314177399250490688259482361263212481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48537059748825528420308449963657500326495902852873337084626935636061293889823437652587890625 : Int) * 177205440403856443697944214688875373567154627923958614541776106314177399250490688259482361263212481 = (48537059748825528420308449963657500326495902852873337084626935636061293889823437652587890625 : Int) * 177205440403856443697944214688875373567154627923958614541776106314177399250490688259482361263212481 := rfl
  have hBridge19 : (q11EdgeS003G025082F02LogP3 * (q11EdgeS003G025082F02LogY ^ 2)) = q11EdgeS003G025082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F02LogY ^ 2) 3 q11EdgeS003G025082F02LogP3 q11EdgeS003G025082F02LogP4 q11EdgeS003G025082F02LogP3_exact hBridge19
theorem q11EdgeS003G025082F02LogP5_exact : (q11EdgeS003G025082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082F02LogP5 := by
  have hBridge1 : q11EdgeS003G025082F02LogP5 = N3.frac (4051275992469077421544818866729105323540469463508603923928809018614109534058466887418971593802987060642242431640625) (646541362117017995196565406030831631423873394690487445677570706843080052555133515858210822176426941511629243938276941849649) := rfl
  have hBridge2 : q11EdgeS003G025082F02LogP4 = N3.frac (48537059748825528420308449963657500326495902852873337084626935636061293889823437652587890625) (177205440403856443697944214688875373567154627923958614541776106314177399250490688259482361263212481) := rfl
  have hBridge3 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt4 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge8 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge10 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge9.trans hBridge8
  have hInt11 : (177205440403856443697944214688875373567154627923958614541776106314177399250490688259482361263212481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (646541362117017995196565406030831631423873394690487445677570706843080052555133515858210822176426941511629243938276941849649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48537059748825528420308449963657500326495902852873337084626935636061293889823437652587890625 : Int) * (83467684557614923200625 : Int) * (646541362117017995196565406030831631423873394690487445677570706843080052555133515858210822176426941511629243938276941849649 : Int) = (4051275992469077421544818866729105323540469463508603923928809018614109534058466887418971593802987060642242431640625 : Int) * 177205440403856443697944214688875373567154627923958614541776106314177399250490688259482361263212481 * 3648541267376052869871729 := rfl
  have hBridge15 : (q11EdgeS003G025082F02LogP4 * (q11EdgeS003G025082F02LogY ^ 2)) = N3.frac (4051275992469077421544818866729105323540469463508603923928809018614109534058466887418971593802987060642242431640625) (646541362117017995196565406030831631423873394690487445677570706843080052555133515858210822176426941511629243938276941849649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (646541362117017995196565406030831631423873394690487445677570706843080052555133515858210822176426941511629243938276941849649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (646541362117017995196565406030831631423873394690487445677570706843080052555133515858210822176426941511629243938276941849649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4051275992469077421544818866729105323540469463508603923928809018614109534058466887418971593802987060642242431640625 : Int) * 646541362117017995196565406030831631423873394690487445677570706843080052555133515858210822176426941511629243938276941849649 = (4051275992469077421544818866729105323540469463508603923928809018614109534058466887418971593802987060642242431640625 : Int) * 646541362117017995196565406030831631423873394690487445677570706843080052555133515858210822176426941511629243938276941849649 := rfl
  have hBridge19 : (q11EdgeS003G025082F02LogP4 * (q11EdgeS003G025082F02LogY ^ 2)) = q11EdgeS003G025082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F02LogY ^ 2) 4 q11EdgeS003G025082F02LogP4 q11EdgeS003G025082F02LogP5 q11EdgeS003G025082F02LogP4_exact hBridge19
theorem q11EdgeS003G025082F02LogP6_exact : (q11EdgeS003G025082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082F02LogP6 := by
  have hBridge1 : q11EdgeS003G025082F02LogP6 = N3.frac (338150626595247285398218165290244447865520278374221406417158042657506973164608915590583912793183515539846611332315912170469760894775390625) (2358932840749464373171158046443302501397686951798371110295666401663012908923694646569121175947063612247631094242190878557284638053459893334633673121) := rfl
  have hBridge2 : q11EdgeS003G025082F02LogP5 = N3.frac (4051275992469077421544818866729105323540469463508603923928809018614109534058466887418971593802987060642242431640625) (646541362117017995196565406030831631423873394690487445677570706843080052555133515858210822176426941511629243938276941849649) := rfl
  have hBridge3 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hInt4 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge8 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge10 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge9.trans hBridge8
  have hInt11 : (646541362117017995196565406030831631423873394690487445677570706843080052555133515858210822176426941511629243938276941849649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2358932840749464373171158046443302501397686951798371110295666401663012908923694646569121175947063612247631094242190878557284638053459893334633673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4051275992469077421544818866729105323540469463508603923928809018614109534058466887418971593802987060642242431640625 : Int) * (83467684557614923200625 : Int) * (2358932840749464373171158046443302501397686951798371110295666401663012908923694646569121175947063612247631094242190878557284638053459893334633673121 : Int) = (338150626595247285398218165290244447865520278374221406417158042657506973164608915590583912793183515539846611332315912170469760894775390625 : Int) * 646541362117017995196565406030831631423873394690487445677570706843080052555133515858210822176426941511629243938276941849649 * 3648541267376052869871729 := rfl
  have hBridge15 : (q11EdgeS003G025082F02LogP5 * (q11EdgeS003G025082F02LogY ^ 2)) = N3.frac (338150626595247285398218165290244447865520278374221406417158042657506973164608915590583912793183515539846611332315912170469760894775390625) (2358932840749464373171158046443302501397686951798371110295666401663012908923694646569121175947063612247631094242190878557284638053459893334633673121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2358932840749464373171158046443302501397686951798371110295666401663012908923694646569121175947063612247631094242190878557284638053459893334633673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2358932840749464373171158046443302501397686951798371110295666401663012908923694646569121175947063612247631094242190878557284638053459893334633673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (338150626595247285398218165290244447865520278374221406417158042657506973164608915590583912793183515539846611332315912170469760894775390625 : Int) * 2358932840749464373171158046443302501397686951798371110295666401663012908923694646569121175947063612247631094242190878557284638053459893334633673121 = (338150626595247285398218165290244447865520278374221406417158042657506973164608915590583912793183515539846611332315912170469760894775390625 : Int) * 2358932840749464373171158046443302501397686951798371110295666401663012908923694646569121175947063612247631094242190878557284638053459893334633673121 := rfl
  have hBridge19 : (q11EdgeS003G025082F02LogP5 * (q11EdgeS003G025082F02LogY ^ 2)) = q11EdgeS003G025082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F02LogY ^ 2) 5 q11EdgeS003G025082F02LogP5 q11EdgeS003G025082F02LogP6 q11EdgeS003G025082F02LogP5_exact hBridge19
def q11EdgeS003G025082F02LogPositive : QI := ⟨((3475439732121 : Rat) / 1099511627776), ((3475439732221 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082F02LogPositive_exact : logPos q11EdgeS003G025082F02LogArgument q11EdgeS003G025082F02LogK = q11EdgeS003G025082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082F02LogArgument q11EdgeS003G025082F02LogK q11EdgeS003G025082F02LogDown q11EdgeS003G025082F02LogUp q11EdgeS003G025082F02LogY q11EdgeS003G025082F02LogH0 q11EdgeS003G025082F02LogP6 q11EdgeS003G025082F02LogPositive
    q11EdgeS003G025082F02LogDown_exact q11EdgeS003G025082F02LogUp_exact q11EdgeS003G025082F02LogY_exact q11EdgeS003G025082F02LogH0_exact q11EdgeS003G025082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F02LogDown = N3.frac (810603883751) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082F02LogUp = N3.frac (101325485469) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G025082F02LogY = N3.frac (-288907744025) (1910115511527) := rfl
  have hBridge7 : q11EdgeS003G025082F02LogH0 = N3.frac (1858096900755212206489945148183415893690047281591048172535953660536349770890323313093465030109902265278286070371522365047124) (1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999) := rfl
  have hBridge8 : q11EdgeS003G025082F02LogP6 = N3.frac (338150626595247285398218165290244447865520278374221406417158042657506973164608915590583912793183515539846611332315912170469760894775390625) (2358932840749464373171158046443302501397686951798371110295666401663012908923694646569121175947063612247631094242190878557284638053459893334633673121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (810603883751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810603883750 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1910115511527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1910115511526 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-288907744025 : Int) * 1 < (0 : Int) * 1910115511527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288907744024 rfl
  have hBridge16 : q11EdgeS003G025082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G025082F02LogY) = N3.frac (288907744025) (1910115511527) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-288907744025) (1910115511527))
  have hInt18 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-288907744025 : Int) * (1858096900755212206489945148183415893690047281591048172535953660536349770890323313093465030109902265278286070371522365047124 : Int) * (3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473 : Int) = (-536818583777032677337152516607665012764320792720053640162461335267497483816248924088696725819280561274786717409618920090597107654434100 : Int) * 1910115511527 * 1843840180852236504819834676458297615542157458932130863598997941737672742472047434114156789169810166533164880861012019348999 := rfl
  have hBridge22 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogH0) = N3.frac (-536818583777032677337152516607665012764320792720053640162461335267497483816248924088696725819280561274786717409618920090597107654434100) (3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-536818583777032677337152516607665012764320792720053640162461335267497483816248924088696725819280561274786717409618920090597107654434100 : Int) * (3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473 : Int) = (-1073637167554065354674305033215330025528641585440107280324922670534994967632497848177393451638561122549573434819237840181194215308868200 : Int) * 1 * 3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogH0)) = N3.frac (-1073637167554065354674305033215330025528641585440107280324922670534994967632497848177393451638561122549573434819237840181194215308868200) (3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2358932840749464373171158046443302501397686951798371110295666401663012908923694646569121175947063612247631094242190878557284638053459893334633673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4505834209766002371211088967005010780460441444388959025907785765023893346004787262842128370556973180381992249772413174420621282187623593729062656318677825565767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288907744025 : Int) * (338150626595247285398218165290244447865520278374221406417158042657506973164608915590583912793183515539846611332315912170469760894775390625 : Int) * (4505834209766002371211088967005010780460441444388959025907785765023893346004787262842128370556973180381992249772413174420621282187623593729062656318677825565767 : Int) = (97694334670273060011404533888779082773609190207986301243843788156065055347693376774677248777535985872435614474560389763780459844590723514556884765625 : Int) * 1910115511527 * 2358932840749464373171158046443302501397686951798371110295666401663012908923694646569121175947063612247631094242190878557284638053459893334633673121 := rfl
  have hBridge32 : ((-q11EdgeS003G025082F02LogY) * q11EdgeS003G025082F02LogP6) = N3.frac (97694334670273060011404533888779082773609190207986301243843788156065055347693376774677248777535985872435614474560389763780459844590723514556884765625) (4505834209766002371211088967005010780460441444388959025907785765023893346004787262842128370556973180381992249772413174420621282187623593729062656318677825565767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1910115511527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-288907744025 : Int) * (-288907744025 : Int) * (3648541267376052869871729 : Int) = (83467684557614923200625 : Int) * 1910115511527 * 1910115511527 := rfl
  have hBridge37 : (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) = N3.frac (83467684557614923200625) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G025082F02LogY ^ 2) = (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogY) := pow_two q11EdgeS003G025082F02LogY
  have hBridge39 : (q11EdgeS003G025082F02LogY ^ 2) = N3.frac (83467684557614923200625) (3648541267376052869871729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3648541267376052869871729 - (83467684557614923200625 : Int) * 1) * (3648541267376052869871729 : Int) = (3565073582818437946671104 : Int) * 1 * 3648541267376052869871729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G025082F02LogY ^ 2)) = N3.frac (3565073582818437946671104) (3648541267376052869871729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4505834209766002371211088967005010780460441444388959025907785765023893346004787262842128370556973180381992249772413174420621282187623593729062656318677825565767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3648541267376052869871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4402754233159314513877978950271327616290692551879997995045432996340232173079130426096177300385536491019409543237528317328508234182581160076635399544336539451392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3565073582818437946671104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (97694334670273060011404533888779082773609190207986301243843788156065055347693376774677248777535985872435614474560389763780459844590723514556884765625 : Int) * 3648541267376052869871729 * (4402754233159314513877978950271327616290692551879997995045432996340232173079130426096177300385536491019409543237528317328508234182581160076635399544336539451392 : Int) = (97694334670273060011404533888779082773609190207986301243843788156065055347693376774677248777535985872435614474560389763780459844590723514556884765625 : Int) * 4505834209766002371211088967005010780460441444388959025907785765023893346004787262842128370556973180381992249772413174420621282187623593729062656318677825565767 * (3565073582818437946671104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G025082F02LogY) * q11EdgeS003G025082F02LogP6) / ((1 : Rat) - (q11EdgeS003G025082F02LogY ^ 2))) = N3.frac (97694334670273060011404533888779082773609190207986301243843788156065055347693376774677248777535985872435614474560389763780459844590723514556884765625) (4402754233159314513877978950271327616290692551879997995045432996340232173079130426096177300385536491019409543237528317328508234182581160076635399544336539451392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4402754233159314513877978950271327616290692551879997995045432996340232173079130426096177300385536491019409543237528317328508234182581160076635399544336539451392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2201377116579657256938989475135663808145346275939998997522716498170116086539565213048088650192768245509704771618764158664254117091290580038317699772168269725696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (97694334670273060011404533888779082773609190207986301243843788156065055347693376774677248777535985872435614474560389763780459844590723514556884765625 : Int) * (2201377116579657256938989475135663808145346275939998997522716498170116086539565213048088650192768245509704771618764158664254117091290580038317699772168269725696 : Int) = (97694334670273060011404533888779082773609190207986301243843788156065055347693376774677248777535985872435614474560389763780459844590723514556884765625 : Int) * 1 * 4402754233159314513877978950271327616290692551879997995045432996340232173079130426096177300385536491019409543237528317328508234182581160076635399544336539451392 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G025082F02LogY) * q11EdgeS003G025082F02LogP6) / ((1 : Rat) - (q11EdgeS003G025082F02LogY ^ 2)))) = N3.frac (97694334670273060011404533888779082773609190207986301243843788156065055347693376774677248777535985872435614474560389763780459844590723514556884765625) (2201377116579657256938989475135663808145346275939998997522716498170116086539565213048088650192768245509704771618764158664254117091290580038317699772168269725696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G025082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G025082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G025082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G025082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((101325485469 : Int) * 1099511627776 - (810603883751 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G025082F02LogUp - q11EdgeS003G025082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (810603883751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (810603883751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (810603883751 : Int) = (1 : Int) * 1099511627776 * (810603883751 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G025082F02LogUp - q11EdgeS003G025082F02LogDown) / q11EdgeS003G025082F02LogDown) = N3.frac (1) (810603883751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2201377116579657256938989475135663808145346275939998997522716498170116086539565213048088650192768245509704771618764158664254117091290580038317699772168269725696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1073637167554065354674305033215330025528641585440107280324922670534994967632497848177393451638561122549573434819237840181194215308868200 : Int) * 2201377116579657256938989475135663808145346275939998997522716498170116086539565213048088650192768245509704771618764158664254117091290580038317699772168269725696 - (97694334670273060011404533888779082773609190207986301243843788156065055347693376774677248777535985872435614474560389763780459844590723514556884765625 : Int) * 3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473) * (169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592 : Int) = (-51672539305839117015314009732642467606618933703681911443437461025791821294791196200363501646753773184833981558854426399726049679288872089091365216776238567605925 : Int) * 3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473 * 2201377116579657256938989475135663808145346275939998997522716498170116086539565213048088650192768245509704771618764158664254117091290580038317699772168269725696 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082F02LogY) * q11EdgeS003G025082F02LogP6) / ((1 : Rat) - (q11EdgeS003G025082F02LogY ^ 2))))) = N3.frac (-51672539305839117015314009732642467606618933703681911443437461025791821294791196200363501646753773184833981558854426399726049679288872089091365216776238567605925) (169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G025082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16165355489409790876798838575882541010588804554689399987149159465703863016466762676687510115131679048943258992638095876421696378329217401785894668813415219200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-51672539305839117015314009732642467606618933703681911443437461025791821294791196200363501646753773184833981558854426399726049679288872089091365216776238567605925 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592) * (16165355489409790876798838575882541010588804554689399987149159465703863016466762676687510115131679048943258992638095876421696378329217401785894668813415219200000000000000000000 : Int) = (51096975541221036578118966922386297065695778269612553544129498500141742221283054867593080369022423146738195418276440419240598906382189421133328617916717704329327185775983692907 : Int) * 169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082F02LogY) * q11EdgeS003G025082F02LogP6) / ((1 : Rat) - (q11EdgeS003G025082F02LogY ^ 2))))) + ((q11EdgeS003G025082F02LogK : Rat) * L2.lo)) = N3.frac (51096975541221036578118966922386297065695778269612553544129498500141742221283054867593080369022423146738195418276440419240598906382189421133328617916717704329327185775983692907) (16165355489409790876798838575882541010588804554689399987149159465703863016466762676687510115131679048943258992638095876421696378329217401785894668813415219200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2201377116579657256938989475135663808145346275939998997522716498170116086539565213048088650192768245509704771618764158664254117091290580038317699772168269725696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1073637167554065354674305033215330025528641585440107280324922670534994967632497848177393451638561122549573434819237840181194215308868200 : Int) * 2201377116579657256938989475135663808145346275939998997522716498170116086539565213048088650192768245509704771618764158664254117091290580038317699772168269725696 + (97694334670273060011404533888779082773609190207986301243843788156065055347693376774677248777535985872435614474560389763780459844590723514556884765625 : Int) * 3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473) * (169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592 : Int) = (-51672539290794189476091958490886169387746954956546096151407570634239877918757177676818721623453476873093439734499341770643749655666681273024393795534478313699675 : Int) * 3521947730222605922205921113998713694594912480101325639699504217686874913733519823111970425457371839912981292616063985529708446420411473 * 2201377116579657256938989475135663808145346275939998997522716498170116086539565213048088650192768245509704771618764158664254117091290580038317699772168269725696 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F02LogY) * q11EdgeS003G025082F02LogP6) / ((1 : Rat) - (q11EdgeS003G025082F02LogY ^ 2))))) = N3.frac (-51672539290794189476091958490886169387746954956546096151407570634239877918757177676818721623453476873093439734499341770643749655666681273024393795534478313699675) (169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (810603883751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-51672539290794189476091958490886169387746954956546096151407570634239877918757177676818721623453476873093439734499341770643749655666681273024393795534478313699675 : Int) * 810603883751 + (1 : Int) * 169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592) * (169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592 : Int) = (-51672539290585078662074810009674880050516173616991527453095649483009719814783167719381760957710471338919547800725253958692934101231340521473752049782541776501083 : Int) * 169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592 * 810603883751 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F02LogY) * q11EdgeS003G025082F02LogP6) / ((1 : Rat) - (q11EdgeS003G025082F02LogY ^ 2))))) + ((q11EdgeS003G025082F02LogUp - q11EdgeS003G025082F02LogDown) / q11EdgeS003G025082F02LogDown)) = N3.frac (-51672539290585078662074810009674880050516173616991527453095649483009719814783167719381760957710471338919547800725253958692934101231340521473752049782541776501083) (169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G025082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16165355489409790876798838575882541010588804554689399987149159465703863016466762676687510115131679048943258992638095876421696378329217401785894668813415219200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-51672539290585078662074810009674880050516173616991527453095649483009719814783167719381760957710471338919547800725253958692934101231340521473752049782541776501083 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592) * (16165355489409790876798838575882541010588804554689399987149159465703863016466762676687510115131679048943258992638095876421696378329217401785894668813415219200000000000000000000 : Int) = (51096975542675775038095805025952538864098971842097296143280897145449187851743247961157803897155914133842415607223487482644143514987646323513637818401360082604206099122492175253 : Int) * 169506037976633608784302189585446113227191663247379922809249170359098938663546521404702826064843154904247267414644840217147567016029374662950462882456956768878592 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F02LogY) * q11EdgeS003G025082F02LogP6) / ((1 : Rat) - (q11EdgeS003G025082F02LogY ^ 2))))) + ((q11EdgeS003G025082F02LogUp - q11EdgeS003G025082F02LogDown) / q11EdgeS003G025082F02LogDown)) + ((q11EdgeS003G025082F02LogK : Rat) * L2.hi)) = N3.frac (51096975542675775038095805025952538864098971842097296143280897145449187851743247961157803897155914133842415607223487482644143514987646323513637818401360082604206099122492175253) (16165355489409790876798838575882541010588804554689399987149159465703863016466762676687510115131679048943258992638095876421696378329217401785894668813415219200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16165355489409790876798838575882541010588804554689399987149159465703863016466762676687510115131679048943258992638095876421696378329217401785894668813415219200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3475439732121 : Int) * 16165355489409790876798838575882541010588804554689399987149159465703863016466762676687510115131679048943258992638095876421696378329217401785894668813415219200000000000000000000 ≤ (51096975541221036578118966922386297065695778269612553544129498500141742221283054867593080369022423146738195418276440419240598906382189421133328617916717704329327185775983692907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3300057365237050843319079978706049201514358453887128873252387783392959746266861578114737413665267759045941859775592208515329194731928633516838742623920484240983875807275384832 rfl
  have hInt115 : (51096975541221036578118966922386297065695778269612553544129498500141742221283054867593080369022423146738195418276440419240598906382189421133328617916717704329327185775983692907 : Int) * 1099511627776 < ((3475439732121 : Int)+1) * 16165355489409790876798838575882541010588804554689399987149159465703863016466762676687510115131679048943258992638095876421696378329217401785894668813415219200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12865298124172740033479758597176491809074446100802271113896771682310903270199901098572772701466411289897317132862503667906367183597288768269055926189494734959016124192724615167 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082F02LogY) * q11EdgeS003G025082F02LogP6) / ((1 : Rat) - (q11EdgeS003G025082F02LogY ^ 2))))) + ((q11EdgeS003G025082F02LogK : Rat) * L2.lo))) = N3.frac (3475439732121) 1099511627776 := root129_rdn_cert (3475439732121 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16165355489409790876798838575882541010588804554689399987149159465703863016466762676687510115131679048943258992638095876421696378329217401785894668813415219200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3475439732221 : Int)-1) * 16165355489409790876798838575882541010588804554689399987149159465703863016466762676687510115131679048943258992638095876421696378329217401785894668813415219200000000000000000000 < (51096975542675775038095805025952538864098971842097296143280897145449187851743247961157803897155914133842415607223487482644143514987646323513637818401360082604206099122492175253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2431716031152444549973451371439491592742687656959930914556409798615997392679593415511642268015206421953301739916111818782123832527903891771535956339866566358576826249094627327 rfl
  have hInt119 : (51096975542675775038095805025952538864098971842097296143280897145449187851743247961157803897155914133842415607223487482644143514987646323513637818401360082604206099122492175253 : Int) * 1099511627776 ≤ (3475439732221 : Int) * 16165355489409790876798838575882541010588804554689399987149159465703863016466762676687510115131679048943258992638095876421696378329217401785894668813415219200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13733639458257346326825387204443049417846116897729469072592749667087865623787169261175867847116472626989957252721984057639572545801313510014358712473548652841423173750905372672 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F02LogY) * q11EdgeS003G025082F02LogP6) / ((1 : Rat) - (q11EdgeS003G025082F02LogY ^ 2))))) + ((q11EdgeS003G025082F02LogUp - q11EdgeS003G025082F02LogDown) / q11EdgeS003G025082F02LogDown)) + ((q11EdgeS003G025082F02LogK : Rat) * L2.hi))) = N3.frac (3475439732221) 1099511627776 := root129_rup_cert (3475439732221 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G025082F02LogPositive.lo = N3.frac (3475439732121) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G025082F02LogPositive.hi = N3.frac (3475439732221) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3475439732121 : Int) * 1099511627776 = (3475439732121 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082F02LogY) * q11EdgeS003G025082F02LogP6) / ((1 : Rat) - (q11EdgeS003G025082F02LogY ^ 2))))) + ((q11EdgeS003G025082F02LogK : Rat) * L2.lo))) = q11EdgeS003G025082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3475439732221 : Int) * 1099511627776 = (3475439732221 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G025082F02LogY * q11EdgeS003G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F02LogY) * q11EdgeS003G025082F02LogP6) / ((1 : Rat) - (q11EdgeS003G025082F02LogY ^ 2))))) + ((q11EdgeS003G025082F02LogUp - q11EdgeS003G025082F02LogDown) / q11EdgeS003G025082F02LogDown)) + ((q11EdgeS003G025082F02LogK : Rat) * L2.hi))) = q11EdgeS003G025082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G025082F02LogValue : QI := ⟨((3475439732121 : Rat) / 1099511627776), ((3475439732221 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082F02LogValue_exact : logI q11EdgeS003G025082F02LogArgument = q11EdgeS003G025082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082F02LogArgument q11EdgeS003G025082F02LogK q11EdgeS003G025082F02LogPositive q11EdgeS003G025082F02LogValue q11EdgeS003G025082F02LogK_exact q11EdgeS003G025082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F02LogArgument = N3.frac (619513311714499992520799909951845893173988521) (26259823981464991623302801929116738025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt7 : (0 : Int) * 26259823981464991623302801929116738025000000 < (619513311714499992520799909951845893173988521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 619513311714499992520799909951845893173988520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082F02LogPositive.lo = N3.frac (3475439732121) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G025082F02LogPositive.hi = N3.frac (3475439732221) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G025082F02LogValue.lo = N3.frac (3475439732121) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G025082F02LogValue.hi = N3.frac (3475439732221) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3475439732121 : Int) * 1099511627776 = (3475439732121 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G025082F02LogPositive.lo = q11EdgeS003G025082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3475439732221 : Int) * 1099511627776 = (3475439732221 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G025082F02LogPositive.hi = q11EdgeS003G025082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082F02AtanMagnitude : Rat := ((24824395050138119208461 : Rat) / 1806300669650000000000)
def q11EdgeS003G025082F02AtanReduced : Rat := ((1806300669650000000000 : Rat) / 24824395050138119208461)
def q11EdgeS003G025082F02AtanRatio : Rat := ((1806300669650000000000 : Rat) / 24824395050138119208461)
def q11EdgeS003G025082F02AtanDown : Rat := ((80003906863 : Rat) / 1099511627776)
def q11EdgeS003G025082F02AtanUp : Rat := ((5000244179 : Rat) / 68719476736)
def q11EdgeS003G025082F02AtanIndex : Nat := 0
theorem q11EdgeS003G025082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082F02AtanArgument = q11EdgeS003G025082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082F02AtanArgument = N3.frac (24824395050138119208461) (1806300669650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (0 : Int) * 1806300669650000000000 ≤ (24824395050138119208461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24824395050138119208461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082F02AtanMagnitude = N3.frac (24824395050138119208461) (1806300669650000000000) := rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24824395050138119208461 : Int) * 1806300669650000000000 = (24824395050138119208461 : Int) * 1806300669650000000000 := rfl
  have hBridge11 : q11EdgeS003G025082F02AtanArgument = q11EdgeS003G025082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082F02AtanMagnitude = q11EdgeS003G025082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G025082F02AtanMagnitude = N3.frac (24824395050138119208461) (1806300669650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (1 : Int) * 1806300669650000000000 < (24824395050138119208461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23018094380488119208460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24824395050138119208461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24824395050138119208461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1806300669650000000000 * (24824395050138119208461 : Int) = (1806300669650000000000 : Int) * 1 * (24824395050138119208461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082F02AtanMagnitude) = N3.frac (1806300669650000000000) (24824395050138119208461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082F02AtanReduced = N3.frac (1806300669650000000000) (24824395050138119208461) := rfl
  have hInt14 : (24824395050138119208461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24824395050138119208461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1806300669650000000000 : Int) * 24824395050138119208461 = (1806300669650000000000 : Int) * 24824395050138119208461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082F02AtanMagnitude) = q11EdgeS003G025082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082F02AtanIndex_exact : atIdx q11EdgeS003G025082F02AtanReduced = q11EdgeS003G025082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G025082F02AtanReduced = N3.frac (1806300669650000000000) (24824395050138119208461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24824395050138119208461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24824395050138119208460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1806300669650000000000 : Int) * 8 < (1 : Int) * 24824395050138119208461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10373989692938119208460 rfl
  have hBridge13 : q11EdgeS003G025082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G025082F02AtanIndex]
theorem q11EdgeS003G025082F02AtanRatio_exact : (q11EdgeS003G025082F02AtanReduced - (q11EdgeS003G025082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082F02AtanReduced * ((q11EdgeS003G025082F02AtanIndex : Rat) / 4)) = q11EdgeS003G025082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G025082F02AtanReduced = N3.frac (1806300669650000000000) (24824395050138119208461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G025082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G025082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G025082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24824395050138119208461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24824395050138119208461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1806300669650000000000 : Int) * 1 - (0 : Int) * 24824395050138119208461) * (24824395050138119208461 : Int) = (1806300669650000000000 : Int) * 24824395050138119208461 * 1 := rfl
  have hBridge16 : (q11EdgeS003G025082F02AtanReduced - ((q11EdgeS003G025082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1806300669650000000000) (24824395050138119208461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24824395050138119208461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1806300669650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24824395050138119208461 * 1 := rfl
  have hBridge22 : (q11EdgeS003G025082F02AtanReduced * ((q11EdgeS003G025082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082F02AtanReduced * ((q11EdgeS003G025082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24824395050138119208461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24824395050138119208461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1806300669650000000000 : Int) * 1 * (24824395050138119208461 : Int) = (1806300669650000000000 : Int) * 24824395050138119208461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082F02AtanReduced - ((q11EdgeS003G025082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082F02AtanReduced * ((q11EdgeS003G025082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1806300669650000000000) (24824395050138119208461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082F02AtanRatio = N3.frac (1806300669650000000000) (24824395050138119208461) := rfl
  have hInt35 : (24824395050138119208461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24824395050138119208461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1806300669650000000000 : Int) * 24824395050138119208461 = (1806300669650000000000 : Int) * 24824395050138119208461 := rfl
  have hBridge38 : ((q11EdgeS003G025082F02AtanReduced - ((q11EdgeS003G025082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082F02AtanReduced * ((q11EdgeS003G025082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082F02AtanDown_exact : rdn q11EdgeS003G025082F02AtanRatio = q11EdgeS003G025082F02AtanDown := by
  have hBridge1 : q11EdgeS003G025082F02AtanRatio = N3.frac (1806300669650000000000) (24824395050138119208461) := rfl
  have hInt2 : 0 < (24824395050138119208461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (80003906863 : Int) * 24824395050138119208461 ≤ (1806300669650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18182035758694874432157 rfl
  have hInt4 : (1806300669650000000000 : Int) * 1099511627776 < ((80003906863 : Int)+1) * 24824395050138119208461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6642359291443244776303 rfl
  have hBridge5 : (rdn q11EdgeS003G025082F02AtanRatio) = N3.frac (80003906863) 1099511627776 := root129_rdn_cert (80003906863 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80003906863 : Int) * 1099511627776 = (80003906863 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082F02AtanRatio) = q11EdgeS003G025082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082F02AtanUp_exact : rup q11EdgeS003G025082F02AtanRatio = q11EdgeS003G025082F02AtanUp := by
  have hBridge1 : q11EdgeS003G025082F02AtanRatio = N3.frac (1806300669650000000000) (24824395050138119208461) := rfl
  have hInt2 : 0 < (24824395050138119208461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((80003906864 : Int)-1) * 24824395050138119208461 < (1806300669650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18182035758694874432156 rfl
  have hInt4 : (1806300669650000000000 : Int) * 1099511627776 ≤ (80003906864 : Int) * 24824395050138119208461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6642359291443244776304 rfl
  have hBridge5 : (rup q11EdgeS003G025082F02AtanRatio) = N3.frac (80003906864) 1099511627776 := root129_rup_cert (80003906864 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082F02AtanUp = N3.frac (5000244179) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80003906864 : Int) * 68719476736 = (5000244179 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082F02AtanRatio) = q11EdgeS003G025082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082F02AtanH0 : Rat := ((8931755042528544086341811519206477204996301126315598661680805181679396297138668097658374294581390748440980904351884259290213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G025082F02AtanH1 : Rat := ((2459257457490969417708292168659979385523156858671706771025045050908380267411055473808003475478660283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G025082F02AtanH2 : Rat := ((1219813511871684236903574438829191731550914916930062015559713228739962175013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G025082F02AtanH3 : Rat := ((144095426245863402906803249167496732053467829210879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G025082F02AtanH4 : Rat := ((13240578389740828715261015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G025082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082F02AtanP1 : Rat := ((6400625113343578500769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G025082F02AtanP2 : Rat := ((40968001841564497129735948609984673733591361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G025082F02AtanP3 : Rat := ((262220821430623692190030692725197426156598900601903726526470256609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G025082F02AtanP4 : Rat := ((1678377174890432028181841774004947133395507840449157643698485517766358448576190933832321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G025082F02AtanP5 : Rat := ((10742663095266346576473984537373952361870443497848408450093339043873023886986510934356539587392071928815554849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G025082F02AtanP6 : Rat := ((68759759191751037401679036798574293973136254905579558130352713530752905861101841240984912094992799009826154639437381361946308178881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G025082F02AtanH6_exact : hsum (-q11EdgeS003G025082F02AtanDown ^ 2) 6 0 = q11EdgeS003G025082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80003906863 : Int) * (80003906863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02AtanDown ^ 2) = (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) := pow_two q11EdgeS003G025082F02AtanDown
  have hBridge8 : (q11EdgeS003G025082F02AtanDown ^ 2) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F02AtanDown ^ 2)) = N3.frac (-6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082F02AtanH5_exact : hsum (-q11EdgeS003G025082F02AtanDown ^ 2) 5 1 = q11EdgeS003G025082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80003906863 : Int) * (80003906863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02AtanDown ^ 2) = (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) := pow_two q11EdgeS003G025082F02AtanDown
  have hBridge8 : (q11EdgeS003G025082F02AtanDown ^ 2) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F02AtanDown ^ 2)) = N3.frac (-6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6400625113343578500769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH6)) = q11EdgeS003G025082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F02AtanDown ^ 2) 5 0 q11EdgeS003G025082F02AtanH6 q11EdgeS003G025082F02AtanH5 q11EdgeS003G025082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_10ed6b00e1aa9f8d : q11EdgeS003G025082F02AtanH4 = N3.frac (13240578389740828715261015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanH4_exact : hsum (-q11EdgeS003G025082F02AtanDown ^ 2) 4 2 = q11EdgeS003G025082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80003906863 : Int) * (80003906863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02AtanDown ^ 2) = (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) := pow_two q11EdgeS003G025082F02AtanDown
  have hBridge8 : (q11EdgeS003G025082F02AtanDown ^ 2) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F02AtanDown ^ 2)) = N3.frac (-6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F02AtanH4 = N3.frac (13240578389740828715261015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10ed6b00e1aa9f8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6400625113343578500769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6400625113343578500769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH5) = N3.frac (-6400625113343578500769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6400625113343578500769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13240578389740828715261015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH5)) = N3.frac (13240578389740828715261015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13240578389740828715261015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13240578389740828715261015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH5)) = q11EdgeS003G025082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F02AtanDown ^ 2) 4 1 q11EdgeS003G025082F02AtanH5 q11EdgeS003G025082F02AtanH4 q11EdgeS003G025082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4602e332085105c6 : q11EdgeS003G025082F02AtanH3 = N3.frac (144095426245863402906803249167496732053467829210879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanH3_exact : hsum (-q11EdgeS003G025082F02AtanDown ^ 2) 3 3 = q11EdgeS003G025082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80003906863 : Int) * (80003906863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02AtanDown ^ 2) = (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) := pow_two q11EdgeS003G025082F02AtanDown
  have hBridge8 : (q11EdgeS003G025082F02AtanDown ^ 2) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F02AtanDown ^ 2)) = N3.frac (-6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F02AtanH3 = N3.frac (144095426245863402906803249167496732053467829210879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4602e332085105c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F02AtanH4 = N3.frac (13240578389740828715261015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10ed6b00e1aa9f8d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6400625113343578500769 : Int) * (13240578389740828715261015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-84747978556569427908792753059326698924213220535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH4) = N3.frac (-84747978556569427908792753059326698924213220535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-84747978556569427908792753059326698924213220535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144095426245863402906803249167496732053467829210879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH4)) = N3.frac (144095426245863402906803249167496732053467829210879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144095426245863402906803249167496732053467829210879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144095426245863402906803249167496732053467829210879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH4)) = q11EdgeS003G025082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F02AtanDown ^ 2) 3 2 q11EdgeS003G025082F02AtanH4 q11EdgeS003G025082F02AtanH3 q11EdgeS003G025082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cc569834da247171 : q11EdgeS003G025082F02AtanH2 = N3.frac (1219813511871684236903574438829191731550914916930062015559713228739962175013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanH2_exact : hsum (-q11EdgeS003G025082F02AtanDown ^ 2) 2 4 = q11EdgeS003G025082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80003906863 : Int) * (80003906863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02AtanDown ^ 2) = (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) := pow_two q11EdgeS003G025082F02AtanDown
  have hBridge8 : (q11EdgeS003G025082F02AtanDown ^ 2) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F02AtanDown ^ 2)) = N3.frac (-6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F02AtanH2 = N3.frac (1219813511871684236903574438829191731550914916930062015559713228739962175013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc569834da247171
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F02AtanH3 = N3.frac (144095426245863402906803249167496732053467829210879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4602e332085105c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6400625113343578500769 : Int) * (144095426245863402906803249167496732053467829210879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-922300803947220699530145837130159983506284720948384483711973751164665951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH3) = N3.frac (-922300803947220699530145837130159983506284720948384483711973751164665951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-922300803947220699530145837130159983506284720948384483711973751164665951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219813511871684236903574438829191731550914916930062015559713228739962175013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH3)) = N3.frac (1219813511871684236903574438829191731550914916930062015559713228739962175013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219813511871684236903574438829191731550914916930062015559713228739962175013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219813511871684236903574438829191731550914916930062015559713228739962175013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH3)) = q11EdgeS003G025082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F02AtanDown ^ 2) 2 3 q11EdgeS003G025082F02AtanH3 q11EdgeS003G025082F02AtanH2 q11EdgeS003G025082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2b2b615ed2dfacc8 : q11EdgeS003G025082F02AtanH1 = N3.frac (2459257457490969417708292168659979385523156858671706771025045050908380267411055473808003475478660283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanH1_exact : hsum (-q11EdgeS003G025082F02AtanDown ^ 2) 1 5 = q11EdgeS003G025082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80003906863 : Int) * (80003906863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02AtanDown ^ 2) = (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) := pow_two q11EdgeS003G025082F02AtanDown
  have hBridge8 : (q11EdgeS003G025082F02AtanDown ^ 2) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F02AtanDown ^ 2)) = N3.frac (-6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F02AtanH1 = N3.frac (2459257457490969417708292168659979385523156858671706771025045050908380267411055473808003475478660283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b2b615ed2dfacc8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F02AtanH2 = N3.frac (1219813511871684236903574438829191731550914916930062015559713228739962175013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc569834da247171
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6400625113343578500769 : Int) * (1219813511871684236903574438829191731550914916930062015559713228739962175013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7807568997681727457957901965853306842966864650227178263788006126283515865584361468517734933084997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH2) = N3.frac (-7807568997681727457957901965853306842966864650227178263788006126283515865584361468517734933084997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7807568997681727457957901965853306842966864650227178263788006126283515865584361468517734933084997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459257457490969417708292168659979385523156858671706771025045050908380267411055473808003475478660283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH2)) = N3.frac (2459257457490969417708292168659979385523156858671706771025045050908380267411055473808003475478660283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459257457490969417708292168659979385523156858671706771025045050908380267411055473808003475478660283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459257457490969417708292168659979385523156858671706771025045050908380267411055473808003475478660283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH2)) = q11EdgeS003G025082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F02AtanDown ^ 2) 1 4 q11EdgeS003G025082F02AtanH2 q11EdgeS003G025082F02AtanH1 q11EdgeS003G025082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_439aeb50e9cf94bf : q11EdgeS003G025082F02AtanH0 = N3.frac (8931755042528544086341811519206477204996301126315598661680805181679396297138668097658374294581390748440980904351884259290213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanH0_exact : hsum (-q11EdgeS003G025082F02AtanDown ^ 2) 0 6 = q11EdgeS003G025082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (80003906863 : Int) * (80003906863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F02AtanDown ^ 2) = (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) := pow_two q11EdgeS003G025082F02AtanDown
  have hBridge8 : (q11EdgeS003G025082F02AtanDown ^ 2) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F02AtanDown ^ 2)) = N3.frac (-6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F02AtanH0 = N3.frac (8931755042528544086341811519206477204996301126315598661680805181679396297138668097658374294581390748440980904351884259290213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_439aeb50e9cf94bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F02AtanH1 = N3.frac (2459257457490969417708292168659979385523156858671706771025045050908380267411055473808003475478660283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2b2b615ed2dfacc8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6400625113343578500769 : Int) * (2459257457490969417708292168659979385523156858671706771025045050908380267411055473808003475478660283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-15740785042594176815948411783958939556129445837660810277429488733947713149686641733346854534286837484423586533685805257627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH1) = N3.frac (-15740785042594176815948411783958939556129445837660810277429488733947713149686641733346854534286837484423586533685805257627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-15740785042594176815948411783958939556129445837660810277429488733947713149686641733346854534286837484423586533685805257627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931755042528544086341811519206477204996301126315598661680805181679396297138668097658374294581390748440980904351884259290213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH1)) = N3.frac (8931755042528544086341811519206477204996301126315598661680805181679396297138668097658374294581390748440980904351884259290213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931755042528544086341811519206477204996301126315598661680805181679396297138668097658374294581390748440980904351884259290213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931755042528544086341811519206477204996301126315598661680805181679396297138668097658374294581390748440980904351884259290213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082F02AtanDown ^ 2)) * q11EdgeS003G025082F02AtanH1)) = q11EdgeS003G025082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F02AtanDown ^ 2) 0 5 q11EdgeS003G025082F02AtanH1 q11EdgeS003G025082F02AtanH0 q11EdgeS003G025082F02AtanH1_exact hBridge33
theorem q11EdgeS003G025082F02AtanP0_exact : (q11EdgeS003G025082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G025082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d32a497715e44d12 : q11EdgeS003G025082F02AtanP1 = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanP1_exact : (q11EdgeS003G025082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G025082F02AtanP1 = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d32a497715e44d12
  have hBridge2 : q11EdgeS003G025082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80003906863 : Int) * (80003906863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F02AtanDown ^ 2) = (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) := pow_two q11EdgeS003G025082F02AtanDown
  have hBridge10 : (q11EdgeS003G025082F02AtanDown ^ 2) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6400625113343578500769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F02AtanP0 * (q11EdgeS003G025082F02AtanDown ^ 2)) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6400625113343578500769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6400625113343578500769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F02AtanP0 * (q11EdgeS003G025082F02AtanDown ^ 2)) = q11EdgeS003G025082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F02AtanDown ^ 2) 0 q11EdgeS003G025082F02AtanP0 q11EdgeS003G025082F02AtanP1 q11EdgeS003G025082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ded437830fe902e5 : q11EdgeS003G025082F02AtanP2 = N3.frac (40968001841564497129735948609984673733591361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanP2_exact : (q11EdgeS003G025082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G025082F02AtanP2 = N3.frac (40968001841564497129735948609984673733591361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ded437830fe902e5
  have hBridge2 : q11EdgeS003G025082F02AtanP1 = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d32a497715e44d12
  have hBridge3 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80003906863 : Int) * (80003906863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F02AtanDown ^ 2) = (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) := pow_two q11EdgeS003G025082F02AtanDown
  have hBridge10 : (q11EdgeS003G025082F02AtanDown ^ 2) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6400625113343578500769 : Int) * (6400625113343578500769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (40968001841564497129735948609984673733591361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F02AtanP1 * (q11EdgeS003G025082F02AtanDown ^ 2)) = N3.frac (40968001841564497129735948609984673733591361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40968001841564497129735948609984673733591361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (40968001841564497129735948609984673733591361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F02AtanP1 * (q11EdgeS003G025082F02AtanDown ^ 2)) = q11EdgeS003G025082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F02AtanDown ^ 2) 1 q11EdgeS003G025082F02AtanP1 q11EdgeS003G025082F02AtanP2 q11EdgeS003G025082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1e480d4210d21a16 : q11EdgeS003G025082F02AtanP3 = N3.frac (262220821430623692190030692725197426156598900601903726526470256609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanP3_exact : (q11EdgeS003G025082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G025082F02AtanP3 = N3.frac (262220821430623692190030692725197426156598900601903726526470256609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1e480d4210d21a16
  have hBridge2 : q11EdgeS003G025082F02AtanP2 = N3.frac (40968001841564497129735948609984673733591361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ded437830fe902e5
  have hBridge3 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80003906863 : Int) * (80003906863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F02AtanDown ^ 2) = (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) := pow_two q11EdgeS003G025082F02AtanDown
  have hBridge10 : (q11EdgeS003G025082F02AtanDown ^ 2) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40968001841564497129735948609984673733591361 : Int) * (6400625113343578500769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (262220821430623692190030692725197426156598900601903726526470256609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F02AtanP2 * (q11EdgeS003G025082F02AtanDown ^ 2)) = N3.frac (262220821430623692190030692725197426156598900601903726526470256609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262220821430623692190030692725197426156598900601903726526470256609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (262220821430623692190030692725197426156598900601903726526470256609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F02AtanP2 * (q11EdgeS003G025082F02AtanDown ^ 2)) = q11EdgeS003G025082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F02AtanDown ^ 2) 2 q11EdgeS003G025082F02AtanP2 q11EdgeS003G025082F02AtanP3 q11EdgeS003G025082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d16e22a7b1056ef6 : q11EdgeS003G025082F02AtanP4 = N3.frac (1678377174890432028181841774004947133395507840449157643698485517766358448576190933832321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanP4_exact : (q11EdgeS003G025082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G025082F02AtanP4 = N3.frac (1678377174890432028181841774004947133395507840449157643698485517766358448576190933832321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d16e22a7b1056ef6
  have hBridge2 : q11EdgeS003G025082F02AtanP3 = N3.frac (262220821430623692190030692725197426156598900601903726526470256609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1e480d4210d21a16
  have hBridge3 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80003906863 : Int) * (80003906863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F02AtanDown ^ 2) = (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) := pow_two q11EdgeS003G025082F02AtanDown
  have hBridge10 : (q11EdgeS003G025082F02AtanDown ^ 2) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (262220821430623692190030692725197426156598900601903726526470256609 : Int) * (6400625113343578500769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1678377174890432028181841774004947133395507840449157643698485517766358448576190933832321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F02AtanP3 * (q11EdgeS003G025082F02AtanDown ^ 2)) = N3.frac (1678377174890432028181841774004947133395507840449157643698485517766358448576190933832321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1678377174890432028181841774004947133395507840449157643698485517766358448576190933832321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1678377174890432028181841774004947133395507840449157643698485517766358448576190933832321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F02AtanP3 * (q11EdgeS003G025082F02AtanDown ^ 2)) = q11EdgeS003G025082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F02AtanDown ^ 2) 3 q11EdgeS003G025082F02AtanP3 q11EdgeS003G025082F02AtanP4 q11EdgeS003G025082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_69f61fd4f8a0a6ea : q11EdgeS003G025082F02AtanP5 = N3.frac (10742663095266346576473984537373952361870443497848408450093339043873023886986510934356539587392071928815554849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanP5_exact : (q11EdgeS003G025082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G025082F02AtanP5 = N3.frac (10742663095266346576473984537373952361870443497848408450093339043873023886986510934356539587392071928815554849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69f61fd4f8a0a6ea
  have hBridge2 : q11EdgeS003G025082F02AtanP4 = N3.frac (1678377174890432028181841774004947133395507840449157643698485517766358448576190933832321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d16e22a7b1056ef6
  have hBridge3 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80003906863 : Int) * (80003906863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F02AtanDown ^ 2) = (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) := pow_two q11EdgeS003G025082F02AtanDown
  have hBridge10 : (q11EdgeS003G025082F02AtanDown ^ 2) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1678377174890432028181841774004947133395507840449157643698485517766358448576190933832321 : Int) * (6400625113343578500769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10742663095266346576473984537373952361870443497848408450093339043873023886986510934356539587392071928815554849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F02AtanP4 * (q11EdgeS003G025082F02AtanDown ^ 2)) = N3.frac (10742663095266346576473984537373952361870443497848408450093339043873023886986510934356539587392071928815554849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10742663095266346576473984537373952361870443497848408450093339043873023886986510934356539587392071928815554849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10742663095266346576473984537373952361870443497848408450093339043873023886986510934356539587392071928815554849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F02AtanP4 * (q11EdgeS003G025082F02AtanDown ^ 2)) = q11EdgeS003G025082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F02AtanDown ^ 2) 4 q11EdgeS003G025082F02AtanP4 q11EdgeS003G025082F02AtanP5 q11EdgeS003G025082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_549fa3b9337e3250 : q11EdgeS003G025082F02AtanP6 = N3.frac (68759759191751037401679036798574293973136254905579558130352713530752905861101841240984912094992799009826154639437381361946308178881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanP6_exact : (q11EdgeS003G025082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G025082F02AtanP6 = N3.frac (68759759191751037401679036798574293973136254905579558130352713530752905861101841240984912094992799009826154639437381361946308178881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_549fa3b9337e3250
  have hBridge2 : q11EdgeS003G025082F02AtanP5 = N3.frac (10742663095266346576473984537373952361870443497848408450093339043873023886986510934356539587392071928815554849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_69f61fd4f8a0a6ea
  have hBridge3 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (80003906863 : Int) * (80003906863 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6400625113343578500769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F02AtanDown ^ 2) = (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanDown) := pow_two q11EdgeS003G025082F02AtanDown
  have hBridge10 : (q11EdgeS003G025082F02AtanDown ^ 2) = N3.frac (6400625113343578500769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10742663095266346576473984537373952361870443497848408450093339043873023886986510934356539587392071928815554849 : Int) * (6400625113343578500769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (68759759191751037401679036798574293973136254905579558130352713530752905861101841240984912094992799009826154639437381361946308178881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F02AtanP5 * (q11EdgeS003G025082F02AtanDown ^ 2)) = N3.frac (68759759191751037401679036798574293973136254905579558130352713530752905861101841240984912094992799009826154639437381361946308178881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68759759191751037401679036798574293973136254905579558130352713530752905861101841240984912094992799009826154639437381361946308178881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (68759759191751037401679036798574293973136254905579558130352713530752905861101841240984912094992799009826154639437381361946308178881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F02AtanP5 * (q11EdgeS003G025082F02AtanDown ^ 2)) = q11EdgeS003G025082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F02AtanDown ^ 2) 5 q11EdgeS003G025082F02AtanP5 q11EdgeS003G025082F02AtanP6 q11EdgeS003G025082F02AtanP5_exact hBridge19
def q11EdgeS003G025082F02AtanSeries : QI := ⟨((11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977 : Rat) / (45045 * 2 ^ 520)), ((11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G025082F02AtanShifted : QI := ⟨((11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977 : Rat) / (45045 * 2 ^ 520)), ((11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G025082F02AtanPositive : QI := ⟨((4418073796317360841278774469105277204033149171123447173308875009595726418196388217316276840075201942259098095344350089375511300317670406733462975382295476274305370939837405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4418073796320043666109672412024627841753820803110130390387045155151254384674198161397449022101386780696312355468067585774629854918029038638415698950783904856097315305547343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G025082F02AtanValue : QI := ⟨((205905708165 : Rat) / 137438953472), ((823622832661 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_8cc18002a8ca6fdc : q11EdgeS003G025082F02AtanSeries.lo = N3.frac (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acda659bfedce94e : q11EdgeS003G025082F02AtanSeries.hi = N3.frac (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanSeries_exact : atser q11EdgeS003G025082F02AtanRatio = q11EdgeS003G025082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082F02AtanRatio q11EdgeS003G025082F02AtanDown q11EdgeS003G025082F02AtanUp q11EdgeS003G025082F02AtanH0 q11EdgeS003G025082F02AtanP6 q11EdgeS003G025082F02AtanSeries
    q11EdgeS003G025082F02AtanDown_exact q11EdgeS003G025082F02AtanUp_exact q11EdgeS003G025082F02AtanH0_exact q11EdgeS003G025082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F02AtanDown = N3.frac (80003906863) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082F02AtanUp = N3.frac (5000244179) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G025082F02AtanH0 = N3.frac (8931755042528544086341811519206477204996301126315598661680805181679396297138668097658374294581390748440980904351884259290213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_439aeb50e9cf94bf
  have hBridge7 : q11EdgeS003G025082F02AtanP6 = N3.frac (68759759191751037401679036798574293973136254905579558130352713530752905861101841240984912094992799009826154639437381361946308178881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_549fa3b9337e3250
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (80003906863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80003906863 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G025082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (80003906863 : Int) * (8931755042528544086341811519206477204996301126315598661680805181679396297138668097658374294581390748440980904351884259290213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (714575298545584245102679719165295537974856633569255153673198584789926215282349075880929965455682911011282098724129659658809943339431819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanH0) = N3.frac (714575298545584245102679719165295537974856633569255153673198584789926215282349075880929965455682911011282098724129659658809943339431819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (80003906863 : Int) * (68759759191751037401679036798574293973136254905579558130352713530752905861101841240984912094992799009826154639437381361946308178881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5501049370299158154167559179852687506212775161474613827697432906653675366778198521201569245636046100637810297594983605201764531949890667560303 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanP6) = N3.frac (5501049370299158154167559179852687506212775161474613827697432906653675366778198521201569245636046100637810297594983605201764531949890667560303) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5501049370299158154167559179852687506212775161474613827697432906653675366778198521201569245636046100637810297594983605201764531949890667560303 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5501049370299158154167559179852687506212775161474613827697432906653675366778198521201569245636046100637810297594983605201764531949890667560303 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanP6) / (13 : Rat)) = N3.frac (5501049370299158154167559179852687506212775161474613827697432906653675366778198521201569245636046100637810297594983605201764531949890667560303) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((714575298545584245102679719165295537974856633569255153673198584789926215282349075880929965455682911011282098724129659658809943339431819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5501049370299158154167559179852687506212775161474613827697432906653675366778198521201569245636046100637810297594983605201764531949890667560303 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanH0) - ((q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanP6) / (13 : Rat))) = N3.frac (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((714575298545584245102679719165295537974856633569255153673198584789926215282349075880929965455682911011282098724129659658809943339431819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5501049370299158154167559179852687506212775161474613827697432906653675366778198521201569245636046100637810297594983605201764531949890667560303 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11230290870117673049747760763436539001703164983775405460324702681147790091082653762850464366860504015998639177944491693279834474875636742124135263527566529233767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanH0) + ((q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanP6) / (13 : Rat))) = N3.frac (11230290870117673049747760763436539001703164983775405460324702681147790091082653762850464366860504015998639177944491693279834474875636742124135263527566529233767) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5000244179 : Int) * 1099511627776 - (80003906863 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G025082F02AtanUp - q11EdgeS003G025082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11230290870117673049747760763436539001703164983775405460324702681147790091082653762850464366860504015998639177944491693279834474875636742124135263527566529233767 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanH0) + ((q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G025082F02AtanUp - q11EdgeS003G025082F02AtanDown)) = N3.frac (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G025082F02AtanSeries.lo = N3.frac (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cc18002a8ca6fdc
  have hBridge52 : q11EdgeS003G025082F02AtanSeries.hi = N3.frac (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acda659bfedce94e
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanH0) - ((q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanP6) / (13 : Rat))) = q11EdgeS003G025082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanH0) + ((q11EdgeS003G025082F02AtanDown * q11EdgeS003G025082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G025082F02AtanUp - q11EdgeS003G025082F02AtanDown)) = q11EdgeS003G025082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_795402e4e77d72b1 : q11EdgeS003G025082F02AtanShifted.lo = N3.frac (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88402cdfa12b0cef : q11EdgeS003G025082F02AtanShifted.hi = N3.frac (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanShifted_exact : atanS q11EdgeS003G025082F02AtanReduced = q11EdgeS003G025082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082F02AtanReduced q11EdgeS003G025082F02AtanRatio q11EdgeS003G025082F02AtanIndex q11EdgeS003G025082F02AtanSeries q11EdgeS003G025082F02AtanShifted
    q11EdgeS003G025082F02AtanIndex_exact q11EdgeS003G025082F02AtanRatio_exact q11EdgeS003G025082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F02AtanSeries.lo = N3.frac (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cc18002a8ca6fdc
  have hBridge5 : q11EdgeS003G025082F02AtanSeries.hi = N3.frac (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acda659bfedce94e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G025082F02AtanSeries.lo) = N3.frac (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G025082F02AtanSeries.hi) = N3.frac (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G025082F02AtanShifted.lo = N3.frac (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_795402e4e77d72b1
  have hBridge17 : q11EdgeS003G025082F02AtanShifted.hi = N3.frac (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88402cdfa12b0cef
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G025082F02AtanSeries.lo) = q11EdgeS003G025082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G025082F02AtanSeries.hi) = q11EdgeS003G025082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G025082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_61ea7c9030a9f597 : q11EdgeS003G025082F02AtanPositive.lo = N3.frac (4418073796317360841278774469105277204033149171123447173308875009595726418196388217316276840075201942259098095344350089375511300317670406733462975382295476274305370939837405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5cbca8abd8dcf9c : q11EdgeS003G025082F02AtanPositive.hi = N3.frac (4418073796320043666109672412024627841753820803110130390387045155151254384674198161397449022101386780696312355468067585774629854918029038638415698950783904856097315305547343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F02AtanPositive_exact : atanP q11EdgeS003G025082F02AtanMagnitude = q11EdgeS003G025082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082F02AtanMagnitude q11EdgeS003G025082F02AtanReduced q11EdgeS003G025082F02AtanShifted q11EdgeS003G025082F02AtanPositive
    q11EdgeS003G025082F02AtanReduced_exact q11EdgeS003G025082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F02AtanMagnitude = N3.frac (24824395050138119208461) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (1 : Int) * 1806300669650000000000 < (24824395050138119208461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23018094380488119208460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082F02AtanShifted.lo = N3.frac (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_795402e4e77d72b1
  have hBridge24 : q11EdgeS003G025082F02AtanShifted.hi = N3.frac (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88402cdfa12b0cef
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11230290870258292213196744633499123048919198160017851063661046306638240816328978632825600709218823204411134173785386097392198236203962196188608804339188370211687 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4418073796317360841278774469105277204033149171123447173308875009595726418196388217316276840075201942259098095344350089375511300317670406733462975382295476274305370939837405557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082F02AtanShifted.hi) = N3.frac (4418073796317360841278774469105277204033149171123447173308875009595726418196388217316276840075201942259098095344350089375511300317670406733462975382295476274305370939837405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11230290870117634927475624590270530620518048604650987405792833662073964147872610652880172593944752089123766920145014273254472141639252693895928850785240336333977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4418073796320043666109672412024627841753820803110130390387045155151254384674198161397449022101386780696312355468067585774629854918029038638415698950783904856097315305547343499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082F02AtanShifted.lo) = N3.frac (4418073796320043666109672412024627841753820803110130390387045155151254384674198161397449022101386780696312355468067585774629854918029038638415698950783904856097315305547343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082F02AtanPositive.lo = N3.frac (4418073796317360841278774469105277204033149171123447173308875009595726418196388217316276840075201942259098095344350089375511300317670406733462975382295476274305370939837405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61ea7c9030a9f597
  have hBridge46 : q11EdgeS003G025082F02AtanPositive.hi = N3.frac (4418073796320043666109672412024627841753820803110130390387045155151254384674198161397449022101386780696312355468067585774629854918029038638415698950783904856097315305547343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5cbca8abd8dcf9c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4418073796317360841278774469105277204033149171123447173308875009595726418196388217316276840075201942259098095344350089375511300317670406733462975382295476274305370939837405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4418073796317360841278774469105277204033149171123447173308875009595726418196388217316276840075201942259098095344350089375511300317670406733462975382295476274305370939837405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082F02AtanShifted.hi) = q11EdgeS003G025082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4418073796320043666109672412024627841753820803110130390387045155151254384674198161397449022101386780696312355468067585774629854918029038638415698950783904856097315305547343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4418073796320043666109672412024627841753820803110130390387045155151254384674198161397449022101386780696312355468067585774629854918029038638415698950783904856097315305547343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082F02AtanShifted.lo) = q11EdgeS003G025082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082F02AtanValue_exact : atanI q11EdgeS003G025082F02AtanArgument = q11EdgeS003G025082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082F02AtanArgument q11EdgeS003G025082F02AtanMagnitude q11EdgeS003G025082F02AtanPositive q11EdgeS003G025082F02AtanValue
    q11EdgeS003G025082F02AtanMagnitude_exact q11EdgeS003G025082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F02AtanArgument = N3.frac (24824395050138119208461) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (0 : Int) * 1806300669650000000000 ≤ (24824395050138119208461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24824395050138119208461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082F02AtanPositive.lo = N3.frac (4418073796317360841278774469105277204033149171123447173308875009595726418196388217316276840075201942259098095344350089375511300317670406733462975382295476274305370939837405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61ea7c9030a9f597
  have hBridge10 : q11EdgeS003G025082F02AtanPositive.hi = N3.frac (4418073796320043666109672412024627841753820803110130390387045155151254384674198161397449022101386780696312355468067585774629854918029038638415698950783904856097315305547343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5cbca8abd8dcf9c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1647245665320 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4418073796317360841278774469105277204033149171123447173308875009595726418196388217316276840075201942259098095344350089375511300317670406733462975382295476274305370939837405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2105271250781145473407135077012252054002231994072273005492094260296389855350899909003702492653245541998110152393381803097059455584256158465486734091121997760112748749737951232 rfl
  have hInt13 : (4418073796317360841278774469105277204033149171123447173308875009595726418196388217316276840075201942259098095344350089375511300317670406733462975382295476274305370939837405557 : Int) * 1099511627776 < ((1647245665320 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 843726347872488737287747520859732022229740825207924063353402933221417081830071397490635533523161513179123661337137064875144370837931992136256936414146840639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G025082F02AtanPositive.lo) = N3.frac (1647245665320) 1099511627776 := root129_rdn_cert (1647245665320 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1647245665322 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4418073796320043666109672412024627841753820803110130390387045155151254384674198161397449022101386780696312355468067585774629854918029038638415698950783904856097315305547343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2106070748985980421697405648299600467434751939671295311892003283886555918419091136249626031629861610328987948829123475369508148349044814977014593372237063865878453218101428223 rfl
  have hInt17 : (4418073796320043666109672412024627841753820803110130390387045155151254384674198161397449022101386780696312355468067585774629854918029038638415698950783904856097315305547343499 : Int) * 1099511627776 ≤ (1647245665322 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 842926849667653788997476949572383608797220879608901756953493909631251018761880170244711994546545444848245864901395392602695678073143335624729077133031774534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G025082F02AtanPositive.hi) = N3.frac (1647245665322) 1099511627776 := root129_rup_cert (1647245665322 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082F02AtanValue.lo = N3.frac (205905708165) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G025082F02AtanValue.hi = N3.frac (823622832661) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1647245665320 : Int) * 137438953472 = (205905708165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082F02AtanPositive.lo) = q11EdgeS003G025082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1647245665322 : Int) * 549755813888 = (823622832661 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082F02AtanPositive.hi) = q11EdgeS003G025082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082F02 : EV := ⟨⟨((3672318605731 : Rat) / 1099511627776), ((3672318605975 : Rat) / 1099511627776)⟩, ⟨((3475439732121 : Rat) / 2199023255552), ((3475439732221 : Rat) / 2199023255552)⟩, ⟨((205905708165 : Rat) / 137438953472), ((823622832661 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G025082F02AtU_exact : edge q11EdgeS003G025082F02U q11EdgeS003G025082Y = q11EdgeS003G025082F02 := by
  refine q11Edge082_exact q11EdgeS003G025082F02U q11EdgeS003G025082Y q11EdgeS003G025082F02LogArgument q11EdgeS003G025082F02AtanArgument q11EdgeS003G025082F02LogValue q11EdgeS003G025082F02AtanValue q11EdgeS003G025082F02
    q11EdgeS003G025082F02LogArgument_exact q11EdgeS003G025082F02AtanArgument_exact q11EdgeS003G025082F02LogValue_exact q11EdgeS003G025082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F02U = N3.frac (24824395050138119208461) (5124434015719686445000) := rfl
  have hBridge5 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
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
  have hInt17 : 0 < (5124434015719686445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5124434015719686444999 rfl
  have hInt18 : (0 : Int) * 5124434015719686445000 ≤ (24824395050138119208461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24824395050138119208461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082F02LogValue.lo = N3.frac (3475439732121) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G025082F02LogValue.hi = N3.frac (3475439732221) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3475439732121 : Int) * (2199023255552 : Int) = (3475439732121 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.lo) = N3.frac (3475439732121) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3475439732221 : Int) * (2199023255552 : Int) = (3475439732221 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.hi) = N3.frac (3475439732221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082F02AtanValue.lo = N3.frac (205905708165) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G025082F02AtanValue.hi = N3.frac (823622832661) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3475439732121 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1276416476569 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.lo) - (1 : Rat)) = N3.frac (1276416476569) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24824395050138119208461 : Int) * (1276416476569 : Int) * (11268749572109313630540545392640000 : Int) = (31686266862854222216860288833050309 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.lo) - (1 : Rat))) = N3.frac (31686266862854222216860288833050309) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1100463825401300159232475136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (205905708165 : Int) * (1100463825401300159232475136 : Int) = (581136903973745269831640625 : Int) * 1024886803143937289 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082F02AtanValue.lo) = N3.frac (581136903973745269831640625) (1100463825401300159232475136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1100463825401300159232475136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31686266862854222216860288833050309 : Int) * 1100463825401300159232475136 + (581136903973745269831640625 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (37637108759545373779936288833050309 : Int) * 11268749572109313630540545392640000 * 1100463825401300159232475136 := rfl
  have hBridge57 : ((q11EdgeS003G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F02AtanValue.lo)) = N3.frac (37637108759545373779936288833050309) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3475439732221 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1276416476669 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.hi) - (1 : Rat)) = N3.frac (1276416476669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24824395050138119208461 : Int) * (1276416476669 : Int) * (11268749572109313630540545392640000 : Int) = (31686266865336661721874100753896409 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.hi) - (1 : Rat))) = N3.frac (31686266865336661721874100753896409) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (823622832661 : Int) * (4401855301605200636929900544 : Int) = (2324547615897803424122890625 : Int) * 1024886803143937289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082F02AtanValue.hi) = N3.frac (2324547615897803424122890625) (4401855301605200636929900544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31686266865336661721874100753896409 : Int) * 4401855301605200636929900544 + (2324547615897803424122890625 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (37637108762035038487628700753896409 : Int) * 11268749572109313630540545392640000 * 4401855301605200636929900544 := rfl
  have hBridge77 : ((q11EdgeS003G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F02AtanValue.hi)) = N3.frac (37637108762035038487628700753896409) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3672318605731 : Int) * 11268749572109313630540545392640000 ≤ (37637108759545373779936288833050309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9804626082049628235596006669942784 rfl
  have hInt80 : (37637108759545373779936288833050309 : Int) * 1099511627776 < ((3672318605731 : Int)+1) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1464123490059685394944538722697215 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F02AtanValue.lo))) = N3.frac (3672318605731) 1099511627776 := root129_rdn_cert (3672318605731 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3672318605975 : Int)-1) * 11268749572109313630540545392640000 < (37637108762035038487628700753896409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8913775430829475827245754439696383 rfl
  have hInt84 : (37637108762035038487628700753896409 : Int) * 1099511627776 ≤ (3672318605975 : Int) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2354974141279837803294790952943616 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F02AtanValue.hi))) = N3.frac (3672318605975) 1099511627776 := root129_rup_cert (3672318605975 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082F02.g.lo = N3.frac (3672318605731) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3672318605731 : Int) * 1099511627776 = (3672318605731 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F02AtanValue.lo))) = q11EdgeS003G025082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082F02.g.hi = N3.frac (3672318605975) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3672318605975 : Int) * 1099511627776 = (3672318605975 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F02AtanValue.hi))) = q11EdgeS003G025082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082F02.l.lo = N3.frac (3475439732121) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3475439732121 : Int) * 2199023255552 = (3475439732121 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.lo) = q11EdgeS003G025082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082F02.l.hi = N3.frac (3475439732221) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3475439732221 : Int) * 2199023255552 = (3475439732221 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F02LogValue.hi) = q11EdgeS003G025082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082F02.a.lo = N3.frac (205905708165) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (205905708165 : Int) * 137438953472 = (205905708165 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G025082F02AtanValue.lo = q11EdgeS003G025082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082F02.a.hi = N3.frac (823622832661) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (823622832661 : Int) * 549755813888 = (823622832661 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G025082F02AtanValue.hi = q11EdgeS003G025082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082F02_exact : edge (q11EdgeS003G025082X + frequencyEdge 2) q11EdgeS003G025082Y = q11EdgeS003G025082F02 := by
  rw [q11EdgeS003G025082F02U_exact]
  exact q11EdgeS003G025082F02AtU_exact

end Li2Lean.P0.Q11Data
end
