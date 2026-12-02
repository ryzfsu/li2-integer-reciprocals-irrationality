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
def q11EdgeS003G025082F01U : Rat := ((19699961034418432763461 : Rat) / 5124434015719686445000)
def q11EdgeS003G025082F01LogArgument : Rat := ((391351186866782605858358863934885609176698521 : Rat) / 26259823981464991623302801929116738025000000)
def q11EdgeS003G025082F01AtanArgument : Rat := ((19699961034418432763461 : Rat) / 1806300669650000000000)
theorem q11EdgeS003G025082F01U_exact : q11EdgeS003G025082X + frequencyEdge 1 = q11EdgeS003G025082F01U := by
  have hBridge1 : q11EdgeS003G025082X = N3.frac (12013310010838903095961) (5124434015719686445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12013310010838903095961 : Int) * 2 + (3 : Int) * 5124434015719686445000) * (5124434015719686445000 : Int) = (19699961034418432763461 : Int) * 5124434015719686445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G025082X + frequencyEdge 1) = N3.frac (19699961034418432763461) (5124434015719686445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G025082F01U = N3.frac (19699961034418432763461) (5124434015719686445000) := rfl
  have hInt9 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19699961034418432763461 : Int) * 5124434015719686445000 = (19699961034418432763461 : Int) * 5124434015719686445000 := rfl
  have hBridge12 : (q11EdgeS003G025082X + frequencyEdge 1) = q11EdgeS003G025082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G025082F01LogArgument_exact : q11EdgeS003G025082F01U ^ 2 + q11EdgeS003G025082Y ^ 2 = q11EdgeS003G025082F01LogArgument := by
  have hBridge1 : q11EdgeS003G025082F01U = N3.frac (19699961034418432763461) (5124434015719686445000) := rfl
  have hInt2 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19699961034418432763461 : Int) * (19699961034418432763461 : Int) * (26259823981464991623302801929116738025000000 : Int) = (388088464757604567427236363934885609176698521 : Int) * 5124434015719686445000 * 5124434015719686445000 := rfl
  have hBridge6 : (q11EdgeS003G025082F01U * q11EdgeS003G025082F01U) = N3.frac (388088464757604567427236363934885609176698521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01U ^ 2) = (q11EdgeS003G025082F01U * q11EdgeS003G025082F01U) := pow_two q11EdgeS003G025082F01U
  have hBridge8 : (q11EdgeS003G025082F01U ^ 2) = N3.frac (388088464757604567427236363934885609176698521) (26259823981464991623302801929116738025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((388088464757604567427236363934885609176698521 : Int) * 1050392959258599664932112077164669521 + (130508884367121537244900000000000000 : Int) * 26259823981464991623302801929116738025000000) * (26259823981464991623302801929116738025000000 : Int) = (391351186866782605858358863934885609176698521 : Int) * 26259823981464991623302801929116738025000000 * 1050392959258599664932112077164669521 := rfl
  have hBridge21 : ((q11EdgeS003G025082F01U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = N3.frac (391351186866782605858358863934885609176698521) (26259823981464991623302801929116738025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G025082F01LogArgument = N3.frac (391351186866782605858358863934885609176698521) (26259823981464991623302801929116738025000000) := rfl
  have hInt23 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (391351186866782605858358863934885609176698521 : Int) * 26259823981464991623302801929116738025000000 = (391351186866782605858358863934885609176698521 : Int) * 26259823981464991623302801929116738025000000 := rfl
  have hBridge26 : ((q11EdgeS003G025082F01U ^ 2) + (q11EdgeS003G025082Y ^ 2)) = q11EdgeS003G025082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G025082F01AtanArgument_exact : q11EdgeS003G025082F01U / q11EdgeS003G025082Y = q11EdgeS003G025082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G025082F01U = N3.frac (19699961034418432763461) (5124434015719686445000) := rfl
  have hBridge2 : q11EdgeS003G025082Y = N3.frac (361260133930000000) (1024886803143937289) := rfl
  have hInt3 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (361260133930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19699961034418432763461 : Int) * 1024886803143937289 * (1806300669650000000000 : Int) = (19699961034418432763461 : Int) * 5124434015719686445000 * (361260133930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G025082F01U / q11EdgeS003G025082Y) = N3.frac (19699961034418432763461) (1806300669650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G025082F01AtanArgument = N3.frac (19699961034418432763461) (1806300669650000000000) := rfl
  have hInt10 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19699961034418432763461 : Int) * 1806300669650000000000 = (19699961034418432763461 : Int) * 1806300669650000000000 := rfl
  have hBridge13 : (q11EdgeS003G025082F01U / q11EdgeS003G025082Y) = q11EdgeS003G025082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G025082F01LogK : Int := 4
def q11EdgeS003G025082F01LogDown : Rat := ((1024129057395 : Rat) / 1099511627776)
def q11EdgeS003G025082F01LogUp : Rat := ((256032264349 : Rat) / 274877906944)
def q11EdgeS003G025082F01LogY : Rat := ((-75382570381 : Rat) / 2123640685171)
theorem q11EdgeS003G025082F01LogK_exact : logRed q11EdgeS003G025082F01LogArgument = q11EdgeS003G025082F01LogK := by
  have hBridge1 : q11EdgeS003G025082F01LogArgument = N3.frac (391351186866782605858358863934885609176698521) (26259823981464991623302801929116738025000000) := rfl
  have hInt2 : (26259823981464991623302801929116738025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5406194452601654214419234719461211153243881 : Int) * 391351186866782605858358863934885609176698521 + (-80568727991155444377457967033077950821771885 : Int) * 26259823981464991623302801929116738025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G025082F01LogArgument.num = (391351186866782605858358863934885609176698521 : Int) ∧ q11EdgeS003G025082F01LogArgument.den = (26259823981464991623302801929116738025000000 : Nat) := N3.canonical hInt2 (5406194452601654214419234719461211153243881) (-80568727991155444377457967033077950821771885) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 391351186866782605858358863934885609176698521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (391351186866782605858358863934885609176698521 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 391351186866782605858358863934885609176698521 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (391351186866782605858358863934885609176698521 : Int) * 1 * (420157183703439865972844830865867808400000000 : Int) = (391351186866782605858358863934885609176698521 : Int) * 26259823981464991623302801929116738025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G025082F01LogArgument / pow2z (4 : Int)) = N3.frac (391351186866782605858358863934885609176698521) (420157183703439865972844830865867808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (420157183703439865972844830865867808400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420157183703439865972844830865867808399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (391351186866782605858358863934885609176698521 : Int) * 3 ≤ (4 : Int) * 420157183703439865972844830865867808400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 506575174213411646316302731658814406069904437 rfl
  have hBridge42 : (q11EdgeS003G025082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (420157183703439865972844830865867808400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420157183703439865972844830865867808399999999 rfl
  have hInt45 : (2 : Int) * 420157183703439865972844830865867808400000000 ≤ (391351186866782605858358863934885609176698521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333739193193468085629386930072921210730095563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G025082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G025082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G025082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 391351186866782605858358863934885609176698521 : Int) - (Nat.log2 26259823981464991623302801929116738025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G025082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G025082F01LogDown_exact : rdn (q11EdgeS003G025082F01LogArgument / pow2z q11EdgeS003G025082F01LogK) = q11EdgeS003G025082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G025082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G025082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F01LogArgument = N3.frac (391351186866782605858358863934885609176698521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (420157183703439865972844830865867808400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (391351186866782605858358863934885609176698521 : Int) * 1 * (420157183703439865972844830865867808400000000 : Int) = (391351186866782605858358863934885609176698521 : Int) * 26259823981464991623302801929116738025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F01LogArgument / pow2z q11EdgeS003G025082F01LogK) = N3.frac (391351186866782605858358863934885609176698521) (420157183703439865972844830865867808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (420157183703439865972844830865867808400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1024129057395 : Int) * 420157183703439865972844830865867808400000000 ≤ (391351186866782605858358863934885609176698521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23971073412476879744776322862690916321719296 rfl
  have hInt18 : (391351186866782605858358863934885609176698521 : Int) * 1099511627776 < ((1024129057395 : Int)+1) * 420157183703439865972844830865867808400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396186110290962986228068508003176892078280703 rfl
  have hBridge19 : (rdn (q11EdgeS003G025082F01LogArgument / pow2z q11EdgeS003G025082F01LogK)) = N3.frac (1024129057395) 1099511627776 := root129_rdn_cert (1024129057395 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082F01LogDown = N3.frac (1024129057395) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1024129057395 : Int) * 1099511627776 = (1024129057395 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G025082F01LogArgument / pow2z q11EdgeS003G025082F01LogK)) = q11EdgeS003G025082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082F01LogUp_exact : rup (q11EdgeS003G025082F01LogArgument / pow2z q11EdgeS003G025082F01LogK) = q11EdgeS003G025082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G025082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G025082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G025082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F01LogArgument = N3.frac (391351186866782605858358863934885609176698521) (26259823981464991623302801929116738025000000) := rfl
  have hInt10 : (26259823981464991623302801929116738025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (420157183703439865972844830865867808400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (391351186866782605858358863934885609176698521 : Int) * 1 * (420157183703439865972844830865867808400000000 : Int) = (391351186866782605858358863934885609176698521 : Int) * 26259823981464991623302801929116738025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F01LogArgument / pow2z q11EdgeS003G025082F01LogK) = N3.frac (391351186866782605858358863934885609176698521) (420157183703439865972844830865867808400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (420157183703439865972844830865867808400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1024129057396 : Int)-1) * 420157183703439865972844830865867808400000000 < (391351186866782605858358863934885609176698521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23971073412476879744776322862690916321719295 rfl
  have hInt18 : (391351186866782605858358863934885609176698521 : Int) * 1099511627776 ≤ (1024129057396 : Int) * 420157183703439865972844830865867808400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 396186110290962986228068508003176892078280704 rfl
  have hBridge19 : (rup (q11EdgeS003G025082F01LogArgument / pow2z q11EdgeS003G025082F01LogK)) = N3.frac (1024129057396) 1099511627776 := root129_rup_cert (1024129057396 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G025082F01LogUp = N3.frac (256032264349) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1024129057396 : Int) * 274877906944 = (256032264349 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G025082F01LogArgument / pow2z q11EdgeS003G025082F01LogK)) = q11EdgeS003G025082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G025082F01LogY_exact : logCoordinate q11EdgeS003G025082F01LogDown = q11EdgeS003G025082F01LogY := by
  have hBridge1 : q11EdgeS003G025082F01LogDown = N3.frac (1024129057395) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1024129057395 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-75382570381 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G025082F01LogDown - (1 : Rat)) = N3.frac (-75382570381) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1024129057395 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2123640685171 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G025082F01LogDown + (1 : Rat)) = N3.frac (2123640685171) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-75382570381 : Int) * 1099511627776 * (2123640685171 : Int) = (-75382570381 : Int) * 1099511627776 * (2123640685171 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G025082F01LogDown - (1 : Rat)) / (q11EdgeS003G025082F01LogDown + (1 : Rat))) = N3.frac (-75382570381) (2123640685171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G025082F01LogDown = ((q11EdgeS003G025082F01LogDown - (1 : Rat)) / (q11EdgeS003G025082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G025082F01LogDown = N3.frac (-75382570381) (2123640685171) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt23 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-75382570381 : Int) * 2123640685171 = (-75382570381 : Int) * 2123640685171 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G025082F01LogDown = q11EdgeS003G025082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G025082F01LogH0 : Rat := ((6466899574413683462393987811828949483179469646673979083714677990234951426321686122258128858422359416632239602586776159695009228 : Rat) / 6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465)
def q11EdgeS003G025082F01LogH1 : Rat := ((478144083064994364098045049061493766315206391563122480667721126484200274787474688719307467197219900483 : Rat) / 1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865)
def q11EdgeS003G025082F01LogH2 : Rat := ((63622471763715147723672481292229706078186515981558449722367114410612019786848 : Rat) / 317826028667231858734018600986237505924045925957325304144903778005489847915265)
def q11EdgeS003G025082F01LogH3 : Rat := ((2015511082127818374393316079291849259454603211610719 : Rat) / 14094750184645563841545059284314839743859039621024133)
def q11EdgeS003G025082F01LogH4 : Rat := ((49659490144104315498658100 : Rat) / 446475126211641879590624859)
def q11EdgeS003G025082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082F01LogP1 : Rat := ((5682531917246418485161 : Rat) / 4509849759713554339299241)
def q11EdgeS003G025082F01LogP2 : Rat := ((32291168990524256702793068837103041977195921 : Rat) / 20338744855188403811753332300598614349002943176081)
def q11EdgeS003G025082F01LogP3 : Rat := ((183495598433851900223045641613143878473695934720396170159328228281 : Rat) / 91724683598046712477350245594873739083418737650021732797952028284412654521)
def q11EdgeS003G025082F01LogP4 : Rat := ((1042719594774595343668337226729617681168020612922028136833669600826292198703390019038241 : Rat) / 413664542284452765138956447712093947096157432409217673764743327807427026888467449034823443770518561)
def q11EdgeS003G025082F01LogP5 : Rat := ((5925287378044889844146957709043833854655223159769432636482439742214427081956510276788883502884767297350041801 : Rat) / 1865564936623556741470111971329075229786902071472683406352166060551068548316365914527601178768214701948882440618919923712201)
def q11EdgeS003G025082F01LogP6 : Rat := ((33670634644597431937955658105342592132052757164359298856759709913477171335940986918966551634425697232494809786421651867162448214961 : Rat) / 8413417581161779600014062219290314213579292931872031854524698904649661409572022893251053121405559599445152485339563986124193752681195227681701739441)
theorem q11EdgeS003G025082F01LogH6_exact : hsum (q11EdgeS003G025082F01LogY ^ 2) 6 0 = q11EdgeS003G025082F01LogH6 := by
  have hBridge1 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt2 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge6 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge8 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G025082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G025082F01LogH5_exact : hsum (q11EdgeS003G025082F01LogY ^ 2) 5 1 = q11EdgeS003G025082F01LogH5 := by
  have hBridge1 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt2 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge6 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge8 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5682531917246418485161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4509849759713554339299241 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH6)) = q11EdgeS003G025082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F01LogY ^ 2) 5 0 q11EdgeS003G025082F01LogH6 q11EdgeS003G025082F01LogH5 q11EdgeS003G025082F01LogH6_exact hBridge32
theorem q11EdgeS003G025082F01LogH4_exact : hsum (q11EdgeS003G025082F01LogY ^ 2) 4 2 = q11EdgeS003G025082F01LogH4 := by
  have hBridge1 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt2 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge6 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge8 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F01LogH4 = N3.frac (49659490144104315498658100) (446475126211641879590624859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49608347356849097732291651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5682531917246418485161 : Int) * (1 : Int) * (49608347356849097732291651 : Int) = (5682531917246418485161 : Int) * 4509849759713554339299241 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH5) = N3.frac (5682531917246418485161) (49608347356849097732291651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49608347356849097732291651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (446475126211641879590624859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49608347356849097732291651 + (5682531917246418485161 : Int) * 9) * (446475126211641879590624859 : Int) = (49659490144104315498658100 : Int) * 9 * 49608347356849097732291651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH5)) = N3.frac (49659490144104315498658100) (446475126211641879590624859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (446475126211641879590624859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (446475126211641879590624859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49659490144104315498658100 : Int) * 446475126211641879590624859 = (49659490144104315498658100 : Int) * 446475126211641879590624859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH5)) = q11EdgeS003G025082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F01LogY ^ 2) 4 1 q11EdgeS003G025082F01LogH5 q11EdgeS003G025082F01LogH4 q11EdgeS003G025082F01LogH5_exact hBridge32
theorem q11EdgeS003G025082F01LogH3_exact : hsum (q11EdgeS003G025082F01LogY ^ 2) 3 3 = q11EdgeS003G025082F01LogH3 := by
  have hBridge1 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt2 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge6 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge8 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F01LogH3 = N3.frac (2015511082127818374393316079291849259454603211610719) (14094750184645563841545059284314839743859039621024133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F01LogH4 = N3.frac (49659490144104315498658100) (446475126211641879590624859) := rfl
  have hInt19 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (446475126211641879590624859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2013535740663651977363579897759262820551291374432019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5682531917246418485161 : Int) * (49659490144104315498658100 : Int) * (2013535740663651977363579897759262820551291374432019 : Int) = (282191637738056718533740218940919843330262454100 : Int) * 4509849759713554339299241 * 446475126211641879590624859 := rfl
  have hBridge23 : ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH4) = N3.frac (282191637738056718533740218940919843330262454100) (2013535740663651977363579897759262820551291374432019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2013535740663651977363579897759262820551291374432019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14094750184645563841545059284314839743859039621024133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2013535740663651977363579897759262820551291374432019 + (282191637738056718533740218940919843330262454100 : Int) * 7) * (14094750184645563841545059284314839743859039621024133 : Int) = (2015511082127818374393316079291849259454603211610719 : Int) * 7 * 2013535740663651977363579897759262820551291374432019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH4)) = N3.frac (2015511082127818374393316079291849259454603211610719) (14094750184645563841545059284314839743859039621024133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14094750184645563841545059284314839743859039621024133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14094750184645563841545059284314839743859039621024133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2015511082127818374393316079291849259454603211610719 : Int) * 14094750184645563841545059284314839743859039621024133 = (2015511082127818374393316079291849259454603211610719 : Int) * 14094750184645563841545059284314839743859039621024133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH4)) = q11EdgeS003G025082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F01LogY ^ 2) 3 2 q11EdgeS003G025082F01LogH4 q11EdgeS003G025082F01LogH3 q11EdgeS003G025082F01LogH4_exact hBridge32
theorem q11EdgeS003G025082F01LogH2_exact : hsum (q11EdgeS003G025082F01LogY ^ 2) 2 4 = q11EdgeS003G025082F01LogH2 := by
  have hBridge1 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt2 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge6 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge8 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F01LogH2 = N3.frac (63622471763715147723672481292229706078186515981558449722367114410612019786848) (317826028667231858734018600986237505924045925957325304144903778005489847915265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F01LogH3 = N3.frac (2015511082127818374393316079291849259454603211610719) (14094750184645563841545059284314839743859039621024133) := rfl
  have hInt19 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14094750184645563841545059284314839743859039621024133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63565205733446371746803720197247501184809185191465060828980755601097969583053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5682531917246418485161 : Int) * (2015511082127818374393316079291849259454603211610719 : Int) * (63565205733446371746803720197247501184809185191465060828980755601097969583053 : Int) = (11453206053755195373752218996440978675466158018677778677271761902810040759 : Int) * 4509849759713554339299241 * 14094750184645563841545059284314839743859039621024133 := rfl
  have hBridge23 : ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH3) = N3.frac (11453206053755195373752218996440978675466158018677778677271761902810040759) (63565205733446371746803720197247501184809185191465060828980755601097969583053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63565205733446371746803720197247501184809185191465060828980755601097969583053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (317826028667231858734018600986237505924045925957325304144903778005489847915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63565205733446371746803720197247501184809185191465060828980755601097969583053 + (11453206053755195373752218996440978675466158018677778677271761902810040759 : Int) * 5) * (317826028667231858734018600986237505924045925957325304144903778005489847915265 : Int) = (63622471763715147723672481292229706078186515981558449722367114410612019786848 : Int) * 5 * 63565205733446371746803720197247501184809185191465060828980755601097969583053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH3)) = N3.frac (63622471763715147723672481292229706078186515981558449722367114410612019786848) (317826028667231858734018600986237505924045925957325304144903778005489847915265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (317826028667231858734018600986237505924045925957325304144903778005489847915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317826028667231858734018600986237505924045925957325304144903778005489847915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63622471763715147723672481292229706078186515981558449722367114410612019786848 : Int) * 317826028667231858734018600986237505924045925957325304144903778005489847915265 = (63622471763715147723672481292229706078186515981558449722367114410612019786848 : Int) * 317826028667231858734018600986237505924045925957325304144903778005489847915265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH3)) = q11EdgeS003G025082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F01LogY ^ 2) 2 3 q11EdgeS003G025082F01LogH3 q11EdgeS003G025082F01LogH2 q11EdgeS003G025082F01LogH3_exact hBridge32
theorem q11EdgeS003G025082F01LogH1_exact : hsum (q11EdgeS003G025082F01LogY ^ 2) 1 5 = q11EdgeS003G025082F01LogH1 := by
  have hBridge1 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt2 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge6 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge8 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F01LogH1 = N3.frac (478144083064994364098045049061493766315206391563122480667721126484200274787474688719307467197219900483) (1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F01LogH2 = N3.frac (63622471763715147723672481292229706078186515981558449722367114410612019786848) (317826028667231858734018600986237505924045925957325304144903778005489847915265) := rfl
  have hInt19 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (317826028667231858734018600986237505924045925957325304144903778005489847915265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5682531917246418485161 : Int) * (63622471763715147723672481292229706078186515981558449722367114410612019786848 : Int) * (1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865 : Int) = (361536726451420362550351954025257419144557130476067469442582866622058731294785084086389642270962528 : Int) * 4509849759713554339299241 * 317826028667231858734018600986237505924045925957325304144903778005489847915265 := rfl
  have hBridge23 : ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH2) = N3.frac (361536726451420362550351954025257419144557130476067469442582866622058731294785084086389642270962528) (1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865 + (361536726451420362550351954025257419144557130476067469442582866622058731294785084086389642270962528 : Int) * 3) * (1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865 : Int) = (478144083064994364098045049061493766315206391563122480667721126484200274787474688719307467197219900483 : Int) * 3 * 1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH2)) = N3.frac (478144083064994364098045049061493766315206391563122480667721126484200274787474688719307467197219900483) (1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (478144083064994364098045049061493766315206391563122480667721126484200274787474688719307467197219900483 : Int) * 1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865 = (478144083064994364098045049061493766315206391563122480667721126484200274787474688719307467197219900483 : Int) * 1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH2)) = q11EdgeS003G025082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F01LogY ^ 2) 1 4 q11EdgeS003G025082F01LogH2 q11EdgeS003G025082F01LogH1 q11EdgeS003G025082F01LogH2_exact hBridge32
theorem q11EdgeS003G025082F01LogH0_exact : hsum (q11EdgeS003G025082F01LogY ^ 2) 0 6 = q11EdgeS003G025082F01LogH0 := by
  have hBridge1 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt2 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge6 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge8 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G025082F01LogH0 = N3.frac (6466899574413683462393987811828949483179469646673979083714677990234951426321686122258128858422359416632239602586776159695009228) (6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G025082F01LogH1 = N3.frac (478144083064994364098045049061493766315206391563122480667721126484200274787474688719307467197219900483) (1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865) := rfl
  have hInt19 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5682531917246418485161 : Int) * (478144083064994364098045049061493766315206391563122480667721126484200274787474688719307467197219900483 : Int) * (6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465 : Int) = (2717069013059353200049831173703811967853969021131080704422590425498906405478228419990773990495474379361945842218624032232763 : Int) * 4509849759713554339299241 * 1433347639015628831206484091322405526688185503297939239594835630852734648168539710905663232664846813865 := rfl
  have hBridge23 : ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH1) = N3.frac (2717069013059353200049831173703811967853969021131080704422590425498906405478228419990773990495474379361945842218624032232763) (6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465 + (2717069013059353200049831173703811967853969021131080704422590425498906405478228419990773990495474379361945842218624032232763 : Int) * 1) * (6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465 : Int) = (6466899574413683462393987811828949483179469646673979083714677990234951426321686122258128858422359416632239602586776159695009228 : Int) * 1 * 6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH1)) = N3.frac (6466899574413683462393987811828949483179469646673979083714677990234951426321686122258128858422359416632239602586776159695009228) (6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6466899574413683462393987811828949483179469646673979083714677990234951426321686122258128858422359416632239602586776159695009228 : Int) * 6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465 = (6466899574413683462393987811828949483179469646673979083714677990234951426321686122258128858422359416632239602586776159695009228 : Int) * 6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G025082F01LogY ^ 2) * q11EdgeS003G025082F01LogH1)) = q11EdgeS003G025082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G025082F01LogY ^ 2) 0 5 q11EdgeS003G025082F01LogH1 q11EdgeS003G025082F01LogH0 q11EdgeS003G025082F01LogH1_exact hBridge32
theorem q11EdgeS003G025082F01LogP0_exact : (q11EdgeS003G025082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G025082F01LogP0 := by
  have hBridge1 : q11EdgeS003G025082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G025082F01LogP1_exact : (q11EdgeS003G025082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G025082F01LogP1 := by
  have hBridge1 : q11EdgeS003G025082F01LogP1 = N3.frac (5682531917246418485161) (4509849759713554339299241) := rfl
  have hBridge2 : q11EdgeS003G025082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt4 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge8 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge10 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5682531917246418485161 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 1 * 4509849759713554339299241 := rfl
  have hBridge15 : (q11EdgeS003G025082F01LogP0 * (q11EdgeS003G025082F01LogY ^ 2)) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5682531917246418485161 : Int) * 4509849759713554339299241 = (5682531917246418485161 : Int) * 4509849759713554339299241 := rfl
  have hBridge19 : (q11EdgeS003G025082F01LogP0 * (q11EdgeS003G025082F01LogY ^ 2)) = q11EdgeS003G025082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F01LogY ^ 2) 0 q11EdgeS003G025082F01LogP0 q11EdgeS003G025082F01LogP1 q11EdgeS003G025082F01LogP0_exact hBridge19
theorem q11EdgeS003G025082F01LogP2_exact : (q11EdgeS003G025082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G025082F01LogP2 := by
  have hBridge1 : q11EdgeS003G025082F01LogP2 = N3.frac (32291168990524256702793068837103041977195921) (20338744855188403811753332300598614349002943176081) := rfl
  have hBridge2 : q11EdgeS003G025082F01LogP1 = N3.frac (5682531917246418485161) (4509849759713554339299241) := rfl
  have hBridge3 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt4 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge8 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge10 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge9.trans hBridge8
  have hInt11 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20338744855188403811753332300598614349002943176081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5682531917246418485161 : Int) * (5682531917246418485161 : Int) * (20338744855188403811753332300598614349002943176081 : Int) = (32291168990524256702793068837103041977195921 : Int) * 4509849759713554339299241 * 4509849759713554339299241 := rfl
  have hBridge15 : (q11EdgeS003G025082F01LogP1 * (q11EdgeS003G025082F01LogY ^ 2)) = N3.frac (32291168990524256702793068837103041977195921) (20338744855188403811753332300598614349002943176081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20338744855188403811753332300598614349002943176081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20338744855188403811753332300598614349002943176081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32291168990524256702793068837103041977195921 : Int) * 20338744855188403811753332300598614349002943176081 = (32291168990524256702793068837103041977195921 : Int) * 20338744855188403811753332300598614349002943176081 := rfl
  have hBridge19 : (q11EdgeS003G025082F01LogP1 * (q11EdgeS003G025082F01LogY ^ 2)) = q11EdgeS003G025082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F01LogY ^ 2) 1 q11EdgeS003G025082F01LogP1 q11EdgeS003G025082F01LogP2 q11EdgeS003G025082F01LogP1_exact hBridge19
theorem q11EdgeS003G025082F01LogP3_exact : (q11EdgeS003G025082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G025082F01LogP3 := by
  have hBridge1 : q11EdgeS003G025082F01LogP3 = N3.frac (183495598433851900223045641613143878473695934720396170159328228281) (91724683598046712477350245594873739083418737650021732797952028284412654521) := rfl
  have hBridge2 : q11EdgeS003G025082F01LogP2 = N3.frac (32291168990524256702793068837103041977195921) (20338744855188403811753332300598614349002943176081) := rfl
  have hBridge3 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt4 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge8 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge10 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge9.trans hBridge8
  have hInt11 : (20338744855188403811753332300598614349002943176081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (91724683598046712477350245594873739083418737650021732797952028284412654521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32291168990524256702793068837103041977195921 : Int) * (5682531917246418485161 : Int) * (91724683598046712477350245594873739083418737650021732797952028284412654521 : Int) = (183495598433851900223045641613143878473695934720396170159328228281 : Int) * 20338744855188403811753332300598614349002943176081 * 4509849759713554339299241 := rfl
  have hBridge15 : (q11EdgeS003G025082F01LogP2 * (q11EdgeS003G025082F01LogY ^ 2)) = N3.frac (183495598433851900223045641613143878473695934720396170159328228281) (91724683598046712477350245594873739083418737650021732797952028284412654521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (91724683598046712477350245594873739083418737650021732797952028284412654521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (91724683598046712477350245594873739083418737650021732797952028284412654521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (183495598433851900223045641613143878473695934720396170159328228281 : Int) * 91724683598046712477350245594873739083418737650021732797952028284412654521 = (183495598433851900223045641613143878473695934720396170159328228281 : Int) * 91724683598046712477350245594873739083418737650021732797952028284412654521 := rfl
  have hBridge19 : (q11EdgeS003G025082F01LogP2 * (q11EdgeS003G025082F01LogY ^ 2)) = q11EdgeS003G025082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F01LogY ^ 2) 2 q11EdgeS003G025082F01LogP2 q11EdgeS003G025082F01LogP3 q11EdgeS003G025082F01LogP2_exact hBridge19
theorem q11EdgeS003G025082F01LogP4_exact : (q11EdgeS003G025082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G025082F01LogP4 := by
  have hBridge1 : q11EdgeS003G025082F01LogP4 = N3.frac (1042719594774595343668337226729617681168020612922028136833669600826292198703390019038241) (413664542284452765138956447712093947096157432409217673764743327807427026888467449034823443770518561) := rfl
  have hBridge2 : q11EdgeS003G025082F01LogP3 = N3.frac (183495598433851900223045641613143878473695934720396170159328228281) (91724683598046712477350245594873739083418737650021732797952028284412654521) := rfl
  have hBridge3 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt4 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge8 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge10 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge9.trans hBridge8
  have hInt11 : (91724683598046712477350245594873739083418737650021732797952028284412654521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (413664542284452765138956447712093947096157432409217673764743327807427026888467449034823443770518561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (183495598433851900223045641613143878473695934720396170159328228281 : Int) * (5682531917246418485161 : Int) * (413664542284452765138956447712093947096157432409217673764743327807427026888467449034823443770518561 : Int) = (1042719594774595343668337226729617681168020612922028136833669600826292198703390019038241 : Int) * 91724683598046712477350245594873739083418737650021732797952028284412654521 * 4509849759713554339299241 := rfl
  have hBridge15 : (q11EdgeS003G025082F01LogP3 * (q11EdgeS003G025082F01LogY ^ 2)) = N3.frac (1042719594774595343668337226729617681168020612922028136833669600826292198703390019038241) (413664542284452765138956447712093947096157432409217673764743327807427026888467449034823443770518561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (413664542284452765138956447712093947096157432409217673764743327807427026888467449034823443770518561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (413664542284452765138956447712093947096157432409217673764743327807427026888467449034823443770518561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1042719594774595343668337226729617681168020612922028136833669600826292198703390019038241 : Int) * 413664542284452765138956447712093947096157432409217673764743327807427026888467449034823443770518561 = (1042719594774595343668337226729617681168020612922028136833669600826292198703390019038241 : Int) * 413664542284452765138956447712093947096157432409217673764743327807427026888467449034823443770518561 := rfl
  have hBridge19 : (q11EdgeS003G025082F01LogP3 * (q11EdgeS003G025082F01LogY ^ 2)) = q11EdgeS003G025082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F01LogY ^ 2) 3 q11EdgeS003G025082F01LogP3 q11EdgeS003G025082F01LogP4 q11EdgeS003G025082F01LogP3_exact hBridge19
theorem q11EdgeS003G025082F01LogP5_exact : (q11EdgeS003G025082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G025082F01LogP5 := by
  have hBridge1 : q11EdgeS003G025082F01LogP5 = N3.frac (5925287378044889844146957709043833854655223159769432636482439742214427081956510276788883502884767297350041801) (1865564936623556741470111971329075229786902071472683406352166060551068548316365914527601178768214701948882440618919923712201) := rfl
  have hBridge2 : q11EdgeS003G025082F01LogP4 = N3.frac (1042719594774595343668337226729617681168020612922028136833669600826292198703390019038241) (413664542284452765138956447712093947096157432409217673764743327807427026888467449034823443770518561) := rfl
  have hBridge3 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt4 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge8 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge10 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge9.trans hBridge8
  have hInt11 : (413664542284452765138956447712093947096157432409217673764743327807427026888467449034823443770518561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1865564936623556741470111971329075229786902071472683406352166060551068548316365914527601178768214701948882440618919923712201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1042719594774595343668337226729617681168020612922028136833669600826292198703390019038241 : Int) * (5682531917246418485161 : Int) * (1865564936623556741470111971329075229786902071472683406352166060551068548316365914527601178768214701948882440618919923712201 : Int) = (5925287378044889844146957709043833854655223159769432636482439742214427081956510276788883502884767297350041801 : Int) * 413664542284452765138956447712093947096157432409217673764743327807427026888467449034823443770518561 * 4509849759713554339299241 := rfl
  have hBridge15 : (q11EdgeS003G025082F01LogP4 * (q11EdgeS003G025082F01LogY ^ 2)) = N3.frac (5925287378044889844146957709043833854655223159769432636482439742214427081956510276788883502884767297350041801) (1865564936623556741470111971329075229786902071472683406352166060551068548316365914527601178768214701948882440618919923712201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1865564936623556741470111971329075229786902071472683406352166060551068548316365914527601178768214701948882440618919923712201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1865564936623556741470111971329075229786902071472683406352166060551068548316365914527601178768214701948882440618919923712201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5925287378044889844146957709043833854655223159769432636482439742214427081956510276788883502884767297350041801 : Int) * 1865564936623556741470111971329075229786902071472683406352166060551068548316365914527601178768214701948882440618919923712201 = (5925287378044889844146957709043833854655223159769432636482439742214427081956510276788883502884767297350041801 : Int) * 1865564936623556741470111971329075229786902071472683406352166060551068548316365914527601178768214701948882440618919923712201 := rfl
  have hBridge19 : (q11EdgeS003G025082F01LogP4 * (q11EdgeS003G025082F01LogY ^ 2)) = q11EdgeS003G025082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F01LogY ^ 2) 4 q11EdgeS003G025082F01LogP4 q11EdgeS003G025082F01LogP5 q11EdgeS003G025082F01LogP4_exact hBridge19
theorem q11EdgeS003G025082F01LogP6_exact : (q11EdgeS003G025082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G025082F01LogP6 := by
  have hBridge1 : q11EdgeS003G025082F01LogP6 = N3.frac (33670634644597431937955658105342592132052757164359298856759709913477171335940986918966551634425697232494809786421651867162448214961) (8413417581161779600014062219290314213579292931872031854524698904649661409572022893251053121405559599445152485339563986124193752681195227681701739441) := rfl
  have hBridge2 : q11EdgeS003G025082F01LogP5 = N3.frac (5925287378044889844146957709043833854655223159769432636482439742214427081956510276788883502884767297350041801) (1865564936623556741470111971329075229786902071472683406352166060551068548316365914527601178768214701948882440618919923712201) := rfl
  have hBridge3 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hInt4 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge8 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge10 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge9.trans hBridge8
  have hInt11 : (1865564936623556741470111971329075229786902071472683406352166060551068548316365914527601178768214701948882440618919923712201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8413417581161779600014062219290314213579292931872031854524698904649661409572022893251053121405559599445152485339563986124193752681195227681701739441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5925287378044889844146957709043833854655223159769432636482439742214427081956510276788883502884767297350041801 : Int) * (5682531917246418485161 : Int) * (8413417581161779600014062219290314213579292931872031854524698904649661409572022893251053121405559599445152485339563986124193752681195227681701739441 : Int) = (33670634644597431937955658105342592132052757164359298856759709913477171335940986918966551634425697232494809786421651867162448214961 : Int) * 1865564936623556741470111971329075229786902071472683406352166060551068548316365914527601178768214701948882440618919923712201 * 4509849759713554339299241 := rfl
  have hBridge15 : (q11EdgeS003G025082F01LogP5 * (q11EdgeS003G025082F01LogY ^ 2)) = N3.frac (33670634644597431937955658105342592132052757164359298856759709913477171335940986918966551634425697232494809786421651867162448214961) (8413417581161779600014062219290314213579292931872031854524698904649661409572022893251053121405559599445152485339563986124193752681195227681701739441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8413417581161779600014062219290314213579292931872031854524698904649661409572022893251053121405559599445152485339563986124193752681195227681701739441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8413417581161779600014062219290314213579292931872031854524698904649661409572022893251053121405559599445152485339563986124193752681195227681701739441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33670634644597431937955658105342592132052757164359298856759709913477171335940986918966551634425697232494809786421651867162448214961 : Int) * 8413417581161779600014062219290314213579292931872031854524698904649661409572022893251053121405559599445152485339563986124193752681195227681701739441 = (33670634644597431937955658105342592132052757164359298856759709913477171335940986918966551634425697232494809786421651867162448214961 : Int) * 8413417581161779600014062219290314213579292931872031854524698904649661409572022893251053121405559599445152485339563986124193752681195227681701739441 := rfl
  have hBridge19 : (q11EdgeS003G025082F01LogP5 * (q11EdgeS003G025082F01LogY ^ 2)) = q11EdgeS003G025082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F01LogY ^ 2) 5 q11EdgeS003G025082F01LogP5 q11EdgeS003G025082F01LogP6 q11EdgeS003G025082F01LogP5_exact hBridge19
def q11EdgeS003G025082F01LogPositive : QI := ⟨((2970402314375 : Rat) / 1099511627776), ((2970402314377 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082F01LogPositive_exact : logPos q11EdgeS003G025082F01LogArgument q11EdgeS003G025082F01LogK = q11EdgeS003G025082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G025082F01LogArgument q11EdgeS003G025082F01LogK q11EdgeS003G025082F01LogDown q11EdgeS003G025082F01LogUp q11EdgeS003G025082F01LogY q11EdgeS003G025082F01LogH0 q11EdgeS003G025082F01LogP6 q11EdgeS003G025082F01LogPositive
    q11EdgeS003G025082F01LogDown_exact q11EdgeS003G025082F01LogUp_exact q11EdgeS003G025082F01LogY_exact q11EdgeS003G025082F01LogH0_exact q11EdgeS003G025082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F01LogDown = N3.frac (1024129057395) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082F01LogUp = N3.frac (256032264349) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G025082F01LogY = N3.frac (-75382570381) (2123640685171) := rfl
  have hBridge7 : q11EdgeS003G025082F01LogH0 = N3.frac (6466899574413683462393987811828949483179469646673979083714677990234951426321686122258128858422359416632239602586776159695009228) (6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465) := rfl
  have hBridge8 : q11EdgeS003G025082F01LogP6 = N3.frac (33670634644597431937955658105342592132052757164359298856759709913477171335940986918966551634425697232494809786421651867162448214961) (8413417581161779600014062219290314213579292931872031854524698904649661409572022893251053121405559599445152485339563986124193752681195227681701739441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1024129057395 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024129057394 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G025082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2123640685171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2123640685170 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-75382570381 : Int) * 1 < (0 : Int) * 2123640685171 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75382570380 rfl
  have hBridge16 : q11EdgeS003G025082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G025082F01LogY) = N3.frac (75382570381) (2123640685171) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-75382570381) (2123640685171))
  have hInt18 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-75382570381 : Int) * (6466899574413683462393987811828949483179469646673979083714677990234951426321686122258128858422359416632239602586776159695009228 : Int) * (13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515 : Int) = (-487491512315098440413370552976451968749069946294654430839443604521637856620810840057714369319390693348357903835653123518101928624154475868 : Int) * 2123640685171 * 6464182505400624109193937980655245671211615677652848003010255399809452519916207893838138084431863942252877656744557535662776465 := rfl
  have hBridge22 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogH0) = N3.frac (-487491512315098440413370552976451968749069946294654430839443604521637856620810840057714369319390693348357903835653123518101928624154475868) (13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-487491512315098440413370552976451968749069946294654430839443604521637856620810840057714369319390693348357903835653123518101928624154475868 : Int) * (13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515 : Int) = (-974983024630196880826741105952903937498139892589308861678887209043275713241621680115428738638781386696715807671306247036203857248308951736 : Int) * 1 * 13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogH0)) = N3.frac (-974983024630196880826741105952903937498139892589308861678887209043275713241621680115428738638781386696715807671306247036203857248308951736) (13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8413417581161779600014062219290314213579292931872031854524698904649661409572022893251053121405559599445152485339563986124193752681195227681701739441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17867075876688139131971553412608707729889409674178439151234769378412680153536688354896164242459020834334379935401085196087178757643851151641184427845747754529411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75382570381 : Int) * (33670634644597431937955658105342592132052757164359298856759709913477171335940986918966551634425697232494809786421651867162448214961 : Int) * (17867075876688139131971553412608707729889409674178439151234769378412680153536688354896164242459020834334379935401085196087178757643851151641184427845747754529411 : Int) = (2538178985869302834474799622383161063511443812947416830841501670157836288668367241281596422366965704143536918942137750018653315324565399670141 : Int) * 2123640685171 * 8413417581161779600014062219290314213579292931872031854524698904649661409572022893251053121405559599445152485339563986124193752681195227681701739441 := rfl
  have hBridge32 : ((-q11EdgeS003G025082F01LogY) * q11EdgeS003G025082F01LogP6) = N3.frac (2538178985869302834474799622383161063511443812947416830841501670157836288668367241281596422366965704143536918942137750018653315324565399670141) (17867075876688139131971553412608707729889409674178439151234769378412680153536688354896164242459020834334379935401085196087178757643851151641184427845747754529411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2123640685171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-75382570381 : Int) * (-75382570381 : Int) * (4509849759713554339299241 : Int) = (5682531917246418485161 : Int) * 2123640685171 * 2123640685171 := rfl
  have hBridge37 : (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) = N3.frac (5682531917246418485161) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G025082F01LogY ^ 2) = (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogY) := pow_two q11EdgeS003G025082F01LogY
  have hBridge39 : (q11EdgeS003G025082F01LogY ^ 2) = N3.frac (5682531917246418485161) (4509849759713554339299241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4509849759713554339299241 - (5682531917246418485161 : Int) * 1) * (4509849759713554339299241 : Int) = (4504167227796307920814080 : Int) * 1 * 4509849759713554339299241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G025082F01LogY ^ 2)) = N3.frac (4504167227796307920814080) (4509849759713554339299241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (17867075876688139131971553412608707729889409674178439151234769378412680153536688354896164242459020834334379935401085196087178757643851151641184427845747754529411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4509849759713554339299241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (17844562880835347655694977523657817243298738458671169631155263275466462483532369138637424358153834627643509972263063116024724722462761083742437653529386213703680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4504167227796307920814080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2538178985869302834474799622383161063511443812947416830841501670157836288668367241281596422366965704143536918942137750018653315324565399670141 : Int) * 4509849759713554339299241 * (17844562880835347655694977523657817243298738458671169631155263275466462483532369138637424358153834627643509972263063116024724722462761083742437653529386213703680 : Int) = (2538178985869302834474799622383161063511443812947416830841501670157836288668367241281596422366965704143536918942137750018653315324565399670141 : Int) * 17867075876688139131971553412608707729889409674178439151234769378412680153536688354896164242459020834334379935401085196087178757643851151641184427845747754529411 * (4504167227796307920814080 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G025082F01LogY) * q11EdgeS003G025082F01LogP6) / ((1 : Rat) - (q11EdgeS003G025082F01LogY ^ 2))) = N3.frac (2538178985869302834474799622383161063511443812947416830841501670157836288668367241281596422366965704143536918942137750018653315324565399670141) (17844562880835347655694977523657817243298738458671169631155263275466462483532369138637424358153834627643509972263063116024724722462761083742437653529386213703680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17844562880835347655694977523657817243298738458671169631155263275466462483532369138637424358153834627643509972263063116024724722462761083742437653529386213703680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (8922281440417673827847488761828908621649369229335584815577631637733231241766184569318712179076917313821754986131531558012362361231380541871218826764693106851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2538178985869302834474799622383161063511443812947416830841501670157836288668367241281596422366965704143536918942137750018653315324565399670141 : Int) * (8922281440417673827847488761828908621649369229335584815577631637733231241766184569318712179076917313821754986131531558012362361231380541871218826764693106851840 : Int) = (2538178985869302834474799622383161063511443812947416830841501670157836288668367241281596422366965704143536918942137750018653315324565399670141 : Int) * 1 * 17844562880835347655694977523657817243298738458671169631155263275466462483532369138637424358153834627643509972263063116024724722462761083742437653529386213703680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G025082F01LogY) * q11EdgeS003G025082F01LogP6) / ((1 : Rat) - (q11EdgeS003G025082F01LogY ^ 2)))) = N3.frac (2538178985869302834474799622383161063511443812947416830841501670157836288668367241281596422366965704143536918942137750018653315324565399670141) (8922281440417673827847488761828908621649369229335584815577631637733231241766184569318712179076917313821754986131531558012362361231380541871218826764693106851840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G025082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G025082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G025082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G025082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((256032264349 : Int) * 1099511627776 - (1024129057395 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G025082F01LogUp - q11EdgeS003G025082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1024129057395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1024129057395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1024129057395 : Int) = (1 : Int) * 1099511627776 * (1024129057395 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G025082F01LogUp - q11EdgeS003G025082F01LogDown) / q11EdgeS003G025082F01LogDown) = N3.frac (1) (1024129057395) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8922281440417673827847488761828908621649369229335584815577631637733231241766184569318712179076917313821754986131531558012362361231380541871218826764693106851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2061047012736482654232769903982477891601004291976520092398432908316376416847988635512622513366767899492825401796383789900855705444448905172251548982644107682775040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-974983024630196880826741105952903937498139892589308861678887209043275713241621680115428738638781386696715807671306247036203857248308951736 : Int) * 8922281440417673827847488761828908621649369229335584815577631637733231241766184569318712179076917313821754986131531558012362361231380541871218826764693106851840 - (2538178985869302834474799622383161063511443812947416830841501670157836288668367241281596422366965704143536918942137750018653315324565399670141 : Int) * 13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515) * (2061047012736482654232769903982477891601004291976520092398432908316376416847988635512622513366767899492825401796383789900855705444448905172251548982644107682775040 : Int) = (-146382886239901776931310245159121797695734313758015504488810908872266868983432448347943309741929816379348806712508056760515549018243227901929803075140537342110667 : Int) * 13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515 * 8922281440417673827847488761828908621649369229335584815577631637733231241766184569318712179076917313821754986131531558012362361231380541871218826764693106851840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082F01LogY) * q11EdgeS003G025082F01LogP6) / ((1 : Rat) - (q11EdgeS003G025082F01LogY ^ 2))))) = N3.frac (-146382886239901776931310245159121797695734313758015504488810908872266868983432448347943309741929816379348806712508056760515549018243227901929803075140537342110667) (2061047012736482654232769903982477891601004291976520092398432908316376416847988635512622513366767899492825401796383789900855705444448905172251548982644107682775040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G025082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2061047012736482654232769903982477891601004291976520092398432908316376416847988635512622513366767899492825401796383789900855705444448905172251548982644107682775040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (196556760095260873244549742124793805275059155652668008079379359084737435993956435729276896797825612973482647113455180158696718735165491597390322588219080704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-146382886239901776931310245159121797695734313758015504488810908872266868983432448347943309741929816379348806712508056760515549018243227901929803075140537342110667 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 2061047012736482654232769903982477891601004291976520092398432908316376416847988635512622513366767899492825401796383789900855705444448905172251548982644107682775040) * (196556760095260873244549742124793805275059155652668008079379359084737435993956435729276896797825612973482647113455180158696718735165491597390322588219080704000000000000000000000 : Int) = (531010896423269347357652771359697967215760114773103250852908337874445376741011918850259815397422816776051798132376335509412839290194460310712004993778146028918599410862173711397 : Int) * 2061047012736482654232769903982477891601004291976520092398432908316376416847988635512622513366767899492825401796383789900855705444448905172251548982644107682775040 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082F01LogY) * q11EdgeS003G025082F01LogP6) / ((1 : Rat) - (q11EdgeS003G025082F01LogY ^ 2))))) + ((q11EdgeS003G025082F01LogK : Rat) * L2.lo)) = N3.frac (531010896423269347357652771359697967215760114773103250852908337874445376741011918850259815397422816776051798132376335509412839290194460310712004993778146028918599410862173711397) (196556760095260873244549742124793805275059155652668008079379359084737435993956435729276896797825612973482647113455180158696718735165491597390322588219080704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (8922281440417673827847488761828908621649369229335584815577631637733231241766184569318712179076917313821754986131531558012362361231380541871218826764693106851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (412209402547296530846553980796495578320200858395304018479686581663275283369597727102524502673353579898565080359276757980171141088889781034450309796528821536555008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-974983024630196880826741105952903937498139892589308861678887209043275713241621680115428738638781386696715807671306247036203857248308951736 : Int) * 8922281440417673827847488761828908621649369229335584815577631637733231241766184569318712179076917313821754986131531558012362361231380541871218826764693106851840 + (2538178985869302834474799622383161063511443812947416830841501670157836288668367241281596422366965704143536918942137750018653315324565399670141 : Int) * 13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515) * (412209402547296530846553980796495578320200858395304018479686581663275283369597727102524502673353579898565080359276757980171141088889781034450309796528821536555008 : Int) = (-29276577247980355151734310737500777633675377643399018629304773458112058626931735347004588875428830181450251915793980289240298493395117478662394279038264538901105 : Int) * 13727600964839372791099635973758386060747167307424619606192217847791048292237248255178502390593792990590550284315449114360129879732813300515 * 8922281440417673827847488761828908621649369229335584815577631637733231241766184569318712179076917313821754986131531558012362361231380541871218826764693106851840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F01LogY) * q11EdgeS003G025082F01LogP6) / ((1 : Rat) - (q11EdgeS003G025082F01LogY ^ 2))))) = N3.frac (-29276577247980355151734310737500777633675377643399018629304773458112058626931735347004588875428830181450251915793980289240298493395117478662394279038264538901105) (412209402547296530846553980796495578320200858395304018479686581663275283369597727102524502673353579898565080359276757980171141088889781034450309796528821536555008) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (412209402547296530846553980796495578320200858395304018479686581663275283369597727102524502673353579898565080359276757980171141088889781034450309796528821536555008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1024129057395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2061047012736482654232769903982477891601004291976520092398432908316376416847988635512622513366767899492825401796383789900855705444448905172251548982644107682775040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-29276577247980355151734310737500777633675377643399018629304773458112058626931735347004588875428830181450251915793980289240298493395117478662394279038264538901105 : Int) * 1024129057395 + (1 : Int) * 412209402547296530846553980796495578320200858395304018479686581663275283369597727102524502673353579898565080359276757980171141088889781034450309796528821536555008) * (2061047012736482654232769903982477891601004291976520092398432908316376416847988635512622513366767899492825401796383789900855705444448905172251548982644107682775040 : Int) = (-146382886237889288174363563431514975481109137566570726967194873355410691863329565413193717473966773442594767754665075446917324592629640195879997973323435933291573 : Int) * 412209402547296530846553980796495578320200858395304018479686581663275283369597727102524502673353579898565080359276757980171141088889781034450309796528821536555008 * 1024129057395 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F01LogY) * q11EdgeS003G025082F01LogP6) / ((1 : Rat) - (q11EdgeS003G025082F01LogY ^ 2))))) + ((q11EdgeS003G025082F01LogUp - q11EdgeS003G025082F01LogDown) / q11EdgeS003G025082F01LogDown)) = N3.frac (-146382886237889288174363563431514975481109137566570726967194873355410691863329565413193717473966773442594767754665075446917324592629640195879997973323435933291573) (2061047012736482654232769903982477891601004291976520092398432908316376416847988635512622513366767899492825401796383789900855705444448905172251548982644107682775040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G025082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2061047012736482654232769903982477891601004291976520092398432908316376416847988635512622513366767899492825401796383789900855705444448905172251548982644107682775040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (196556760095260873244549742124793805275059155652668008079379359084737435993956435729276896797825612973482647113455180158696718735165491597390322588219080704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-146382886237889288174363563431514975481109137566570726967194873355410691863329565413193717473966773442594767754665075446917324592629640195879997973323435933291573 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 2061047012736482654232769903982477891601004291976520092398432908316376416847988635512622513366767899492825401796383789900855705444448905172251548982644107682775040) * (196556760095260873244549742124793805275059155652668008079379359084737435993956435729276896797825612973482647113455180158696718735165491597390322588219080704000000000000000000000 : Int) = (531010896423461273242394637450334483103168967904147132182255953372488652334740615155345483764365699073453658275209096597933797812304362012224649563517954781885299029767296127963 : Int) * 2061047012736482654232769903982477891601004291976520092398432908316376416847988635512622513366767899492825401796383789900855705444448905172251548982644107682775040 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F01LogY) * q11EdgeS003G025082F01LogP6) / ((1 : Rat) - (q11EdgeS003G025082F01LogY ^ 2))))) + ((q11EdgeS003G025082F01LogUp - q11EdgeS003G025082F01LogDown) / q11EdgeS003G025082F01LogDown)) + ((q11EdgeS003G025082F01LogK : Rat) * L2.hi)) = N3.frac (531010896423461273242394637450334483103168967904147132182255953372488652334740615155345483764365699073453658275209096597933797812304362012224649563517954781885299029767296127963) (196556760095260873244549742124793805275059155652668008079379359084737435993956435729276896797825612973482647113455180158696718735165491597390322588219080704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (196556760095260873244549742124793805275059155652668008079379359084737435993956435729276896797825612973482647113455180158696718735165491597390322588219080704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2970402314375 : Int) * 196556760095260873244549742124793805275059155652668008079379359084737435993956435729276896797825612973482647113455180158696718735165491597390322588219080704000000000000000000000 ≤ (531010896423269347357652771359697967215760114773103250852908337874445376741011918850259815397422816776051798132376335509412839290194460310712004993778146028918599410862173711397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127273041903893726002115478419886979592925405688859981145766478055959669296352834662402384673832529312181036751107983301600552285953413979852659775215287239143233003790712963072 rfl
  have hInt115 : (531010896423269347357652771359697967215760114773103250852908337874445376741011918850259815397422816776051798132376335509412839290194460310712004993778146028918599410862173711397 : Int) * 1099511627776 < ((2970402314375 : Int)+1) * 196556760095260873244549742124793805275059155652668008079379359084737435993956435729276896797825612973482647113455180158696718735165491597390322588219080704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69283718191367147242434263704906825682133749963808026933612881028777766697603601066874512123993083661301610362347196857096166449212077617537662813003793464856766996209287036927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082F01LogY) * q11EdgeS003G025082F01LogP6) / ((1 : Rat) - (q11EdgeS003G025082F01LogY ^ 2))))) + ((q11EdgeS003G025082F01LogK : Rat) * L2.lo))) = N3.frac (2970402314375) 1099511627776 := root129_rdn_cert (2970402314375 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (196556760095260873244549742124793805275059155652668008079379359084737435993956435729276896797825612973482647113455180158696718735165491597390322588219080704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2970402314377 : Int)-1) * 196556760095260873244549742124793805275059155652668008079379359084737435993956435729276896797825612973482647113455180158696718735165491597390322588219080704000000000000000000000 < (531010896423461273242394637450334483103168967904147132182255953372488652334740615155345483764365699073453658275209096597933797812304362012224649563517954781885299029767296127963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141741023753510999649138871605286423265238448552163449464114009922833965029496332199405671509500697595043393817845536079741139348307834703606611948344773639953244146820121100287 rfl
  have hInt119 : (531010896423461273242394637450334483103168967904147132182255953372488652334740615155345483764365699073453658275209096597933797812304362012224649563517954781885299029767296127963 : Int) * 1099511627776 ≤ (2970402314377 : Int) * 196556760095260873244549742124793805275059155652668008079379359084737435993956435729276896797825612973482647113455180158696718735165491597390322588219080704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54815736341749873595410870519507382009820707100504558615265349161903470964460103529871225288324915378439253295609644078955579386857656893783710639874307064046755853179878899712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F01LogY) * q11EdgeS003G025082F01LogP6) / ((1 : Rat) - (q11EdgeS003G025082F01LogY ^ 2))))) + ((q11EdgeS003G025082F01LogUp - q11EdgeS003G025082F01LogDown) / q11EdgeS003G025082F01LogDown)) + ((q11EdgeS003G025082F01LogK : Rat) * L2.hi))) = N3.frac (2970402314377) 1099511627776 := root129_rup_cert (2970402314377 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G025082F01LogPositive.lo = N3.frac (2970402314375) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G025082F01LogPositive.hi = N3.frac (2970402314377) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2970402314375 : Int) * 1099511627776 = (2970402314375 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G025082F01LogY) * q11EdgeS003G025082F01LogP6) / ((1 : Rat) - (q11EdgeS003G025082F01LogY ^ 2))))) + ((q11EdgeS003G025082F01LogK : Rat) * L2.lo))) = q11EdgeS003G025082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2970402314377 : Int) * 1099511627776 = (2970402314377 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G025082F01LogY * q11EdgeS003G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G025082F01LogY) * q11EdgeS003G025082F01LogP6) / ((1 : Rat) - (q11EdgeS003G025082F01LogY ^ 2))))) + ((q11EdgeS003G025082F01LogUp - q11EdgeS003G025082F01LogDown) / q11EdgeS003G025082F01LogDown)) + ((q11EdgeS003G025082F01LogK : Rat) * L2.hi))) = q11EdgeS003G025082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G025082F01LogValue : QI := ⟨((2970402314375 : Rat) / 1099511627776), ((2970402314377 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G025082F01LogValue_exact : logI q11EdgeS003G025082F01LogArgument = q11EdgeS003G025082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G025082F01LogArgument q11EdgeS003G025082F01LogK q11EdgeS003G025082F01LogPositive q11EdgeS003G025082F01LogValue q11EdgeS003G025082F01LogK_exact q11EdgeS003G025082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F01LogArgument = N3.frac (391351186866782605858358863934885609176698521) (26259823981464991623302801929116738025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26259823981464991623302801929116738025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26259823981464991623302801929116738024999999 rfl
  have hInt7 : (0 : Int) * 26259823981464991623302801929116738025000000 < (391351186866782605858358863934885609176698521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391351186866782605858358863934885609176698520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G025082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082F01LogPositive.lo = N3.frac (2970402314375) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G025082F01LogPositive.hi = N3.frac (2970402314377) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G025082F01LogValue.lo = N3.frac (2970402314375) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G025082F01LogValue.hi = N3.frac (2970402314377) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2970402314375 : Int) * 1099511627776 = (2970402314375 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G025082F01LogPositive.lo = q11EdgeS003G025082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2970402314377 : Int) * 1099511627776 = (2970402314377 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G025082F01LogPositive.hi = q11EdgeS003G025082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G025082F01AtanMagnitude : Rat := ((19699961034418432763461 : Rat) / 1806300669650000000000)
def q11EdgeS003G025082F01AtanReduced : Rat := ((1806300669650000000000 : Rat) / 19699961034418432763461)
def q11EdgeS003G025082F01AtanRatio : Rat := ((1806300669650000000000 : Rat) / 19699961034418432763461)
def q11EdgeS003G025082F01AtanDown : Rat := ((100814848621 : Rat) / 1099511627776)
def q11EdgeS003G025082F01AtanUp : Rat := ((50407424311 : Rat) / 549755813888)
def q11EdgeS003G025082F01AtanIndex : Nat := 0
theorem q11EdgeS003G025082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G025082F01AtanArgument = q11EdgeS003G025082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G025082F01AtanArgument = N3.frac (19699961034418432763461) (1806300669650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (0 : Int) * 1806300669650000000000 ≤ (19699961034418432763461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19699961034418432763461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G025082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G025082F01AtanMagnitude = N3.frac (19699961034418432763461) (1806300669650000000000) := rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19699961034418432763461 : Int) * 1806300669650000000000 = (19699961034418432763461 : Int) * 1806300669650000000000 := rfl
  have hBridge11 : q11EdgeS003G025082F01AtanArgument = q11EdgeS003G025082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G025082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G025082F01AtanMagnitude = q11EdgeS003G025082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G025082F01AtanMagnitude = N3.frac (19699961034418432763461) (1806300669650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt5 : (1 : Int) * 1806300669650000000000 < (19699961034418432763461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17893660364768432763460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G025082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1806300669650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19699961034418432763461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19699961034418432763461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1806300669650000000000 * (19699961034418432763461 : Int) = (1806300669650000000000 : Int) * 1 * (19699961034418432763461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G025082F01AtanMagnitude) = N3.frac (1806300669650000000000) (19699961034418432763461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G025082F01AtanReduced = N3.frac (1806300669650000000000) (19699961034418432763461) := rfl
  have hInt14 : (19699961034418432763461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19699961034418432763461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1806300669650000000000 : Int) * 19699961034418432763461 = (1806300669650000000000 : Int) * 19699961034418432763461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G025082F01AtanMagnitude) = q11EdgeS003G025082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G025082F01AtanIndex_exact : atIdx q11EdgeS003G025082F01AtanReduced = q11EdgeS003G025082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G025082F01AtanReduced = N3.frac (1806300669650000000000) (19699961034418432763461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19699961034418432763461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19699961034418432763460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1806300669650000000000 : Int) * 8 < (1 : Int) * 19699961034418432763461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5249555677218432763460 rfl
  have hBridge13 : q11EdgeS003G025082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G025082F01AtanIndex]
theorem q11EdgeS003G025082F01AtanRatio_exact : (q11EdgeS003G025082F01AtanReduced - (q11EdgeS003G025082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G025082F01AtanReduced * ((q11EdgeS003G025082F01AtanIndex : Rat) / 4)) = q11EdgeS003G025082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G025082F01AtanReduced = N3.frac (1806300669650000000000) (19699961034418432763461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G025082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G025082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G025082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G025082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19699961034418432763461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19699961034418432763461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1806300669650000000000 : Int) * 1 - (0 : Int) * 19699961034418432763461) * (19699961034418432763461 : Int) = (1806300669650000000000 : Int) * 19699961034418432763461 * 1 := rfl
  have hBridge16 : (q11EdgeS003G025082F01AtanReduced - ((q11EdgeS003G025082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1806300669650000000000) (19699961034418432763461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19699961034418432763461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1806300669650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19699961034418432763461 * 1 := rfl
  have hBridge22 : (q11EdgeS003G025082F01AtanReduced * ((q11EdgeS003G025082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G025082F01AtanReduced * ((q11EdgeS003G025082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19699961034418432763461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19699961034418432763461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1806300669650000000000 : Int) * 1 * (19699961034418432763461 : Int) = (1806300669650000000000 : Int) * 19699961034418432763461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082F01AtanReduced - ((q11EdgeS003G025082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082F01AtanReduced * ((q11EdgeS003G025082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1806300669650000000000) (19699961034418432763461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G025082F01AtanRatio = N3.frac (1806300669650000000000) (19699961034418432763461) := rfl
  have hInt35 : (19699961034418432763461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19699961034418432763461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1806300669650000000000 : Int) * 19699961034418432763461 = (1806300669650000000000 : Int) * 19699961034418432763461 := rfl
  have hBridge38 : ((q11EdgeS003G025082F01AtanReduced - ((q11EdgeS003G025082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G025082F01AtanReduced * ((q11EdgeS003G025082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G025082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G025082F01AtanDown_exact : rdn q11EdgeS003G025082F01AtanRatio = q11EdgeS003G025082F01AtanDown := by
  have hBridge1 : q11EdgeS003G025082F01AtanRatio = N3.frac (1806300669650000000000) (19699961034418432763461) := rfl
  have hInt2 : 0 < (19699961034418432763461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (100814848621 : Int) * 19699961034418432763461 ≤ (1806300669650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15257470378012584962719 rfl
  have hInt4 : (1806300669650000000000 : Int) * 1099511627776 < ((100814848621 : Int)+1) * 19699961034418432763461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4442490656405847800741 rfl
  have hBridge5 : (rdn q11EdgeS003G025082F01AtanRatio) = N3.frac (100814848621) 1099511627776 := root129_rdn_cert (100814848621 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100814848621 : Int) * 1099511627776 = (100814848621 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G025082F01AtanRatio) = q11EdgeS003G025082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G025082F01AtanUp_exact : rup q11EdgeS003G025082F01AtanRatio = q11EdgeS003G025082F01AtanUp := by
  have hBridge1 : q11EdgeS003G025082F01AtanRatio = N3.frac (1806300669650000000000) (19699961034418432763461) := rfl
  have hInt2 : 0 < (19699961034418432763461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((100814848622 : Int)-1) * 19699961034418432763461 < (1806300669650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15257470378012584962718 rfl
  have hInt4 : (1806300669650000000000 : Int) * 1099511627776 ≤ (100814848622 : Int) * 19699961034418432763461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4442490656405847800742 rfl
  have hBridge5 : (rup q11EdgeS003G025082F01AtanRatio) = N3.frac (100814848622) 1099511627776 := root129_rup_cert (100814848622 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G025082F01AtanUp = N3.frac (50407424311) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100814848622 : Int) * 549755813888 = (50407424311 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G025082F01AtanRatio) = q11EdgeS003G025082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G025082F01AtanH0 : Rat := ((8922547210143360406373475042149861170651205324881724191877183826993268084919813441224495007012584228179137055448416799536493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G025082F01AtanH1 : Rat := ((2454694665127702317776606713516824647848358269893252586915031273607365507739821928368243841187245467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G025082F01AtanH2 : Rat := ((1217119951689746384164649198288613014719693809980928676082180548144010459293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G025082F01AtanH3 : Rat := ((143749064862401660705365016635647259425863901525295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G025082F01AtanH4 : Rat := ((13206711312438644611353167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G025082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G025082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G025082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G025082F01AtanP1 : Rat := ((10163633702475145601641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G025082F01AtanP2 : Rat := ((103299450038088636504616831552722787861892881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G025082F01AtanP3 : Rat := ((1049897771854265128979083153323381836278824628095805366959839817721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G025082F01AtanP4 : Rat := ((10670776378171570405804426551058649864808513970293617001010414765183262306418032318480161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G025082F01AtanP5 : Rat := ((108453862428760242576882587875111052316769313160505637270623933811782140612326515080836275019601660221067544201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G025082F01AtanP6 : Rat := ((1102285331344550551246102727185389239733538463720247212539755498477969011175598072959461561282184956081600832573559857454682505633841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G025082F01AtanH6_exact : hsum (-q11EdgeS003G025082F01AtanDown ^ 2) 6 0 = q11EdgeS003G025082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100814848621 : Int) * (100814848621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01AtanDown ^ 2) = (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) := pow_two q11EdgeS003G025082F01AtanDown
  have hBridge8 : (q11EdgeS003G025082F01AtanDown ^ 2) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F01AtanDown ^ 2)) = N3.frac (-10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G025082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G025082F01AtanH5_exact : hsum (-q11EdgeS003G025082F01AtanDown ^ 2) 5 1 = q11EdgeS003G025082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100814848621 : Int) * (100814848621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01AtanDown ^ 2) = (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) := pow_two q11EdgeS003G025082F01AtanDown
  have hBridge8 : (q11EdgeS003G025082F01AtanDown ^ 2) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F01AtanDown ^ 2)) = N3.frac (-10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10163633702475145601641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH6)) = q11EdgeS003G025082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F01AtanDown ^ 2) 5 0 q11EdgeS003G025082F01AtanH6 q11EdgeS003G025082F01AtanH5 q11EdgeS003G025082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6ea9ada0dd627e90 : q11EdgeS003G025082F01AtanH4 = N3.frac (13206711312438644611353167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanH4_exact : hsum (-q11EdgeS003G025082F01AtanDown ^ 2) 4 2 = q11EdgeS003G025082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100814848621 : Int) * (100814848621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01AtanDown ^ 2) = (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) := pow_two q11EdgeS003G025082F01AtanDown
  have hBridge8 : (q11EdgeS003G025082F01AtanDown ^ 2) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F01AtanDown ^ 2)) = N3.frac (-10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F01AtanH4 = N3.frac (13206711312438644611353167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6ea9ada0dd627e90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10163633702475145601641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10163633702475145601641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH5) = N3.frac (-10163633702475145601641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10163633702475145601641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13206711312438644611353167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH5)) = N3.frac (13206711312438644611353167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13206711312438644611353167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13206711312438644611353167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH5)) = q11EdgeS003G025082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F01AtanDown ^ 2) 4 1 q11EdgeS003G025082F01AtanH5 q11EdgeS003G025082F01AtanH4 q11EdgeS003G025082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_665f1b71811d77e2 : q11EdgeS003G025082F01AtanH3 = N3.frac (143749064862401660705365016635647259425863901525295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanH3_exact : hsum (-q11EdgeS003G025082F01AtanDown ^ 2) 3 3 = q11EdgeS003G025082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100814848621 : Int) * (100814848621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01AtanDown ^ 2) = (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) := pow_two q11EdgeS003G025082F01AtanDown
  have hBridge8 : (q11EdgeS003G025082F01AtanDown ^ 2) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F01AtanDown ^ 2)) = N3.frac (-10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F01AtanH3 = N3.frac (143749064862401660705365016635647259425863901525295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_665f1b71811d77e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F01AtanH4 = N3.frac (13206711312438644611353167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6ea9ada0dd627e90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10163633702475145601641 : Int) * (13206711312438644611353167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-134228176193961170971397400466394217153345747047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH4) = N3.frac (-134228176193961170971397400466394217153345747047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-134228176193961170971397400466394217153345747047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143749064862401660705365016635647259425863901525295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH4)) = N3.frac (143749064862401660705365016635647259425863901525295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143749064862401660705365016635647259425863901525295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143749064862401660705365016635647259425863901525295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH4)) = q11EdgeS003G025082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F01AtanDown ^ 2) 3 2 q11EdgeS003G025082F01AtanH4 q11EdgeS003G025082F01AtanH3 q11EdgeS003G025082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a03f0ce9b65944a5 : q11EdgeS003G025082F01AtanH2 = N3.frac (1217119951689746384164649198288613014719693809980928676082180548144010459293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanH2_exact : hsum (-q11EdgeS003G025082F01AtanDown ^ 2) 2 4 = q11EdgeS003G025082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100814848621 : Int) * (100814848621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01AtanDown ^ 2) = (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) := pow_two q11EdgeS003G025082F01AtanDown
  have hBridge8 : (q11EdgeS003G025082F01AtanDown ^ 2) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F01AtanDown ^ 2)) = N3.frac (-10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F01AtanH2 = N3.frac (1217119951689746384164649198288613014719693809980928676082180548144010459293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a03f0ce9b65944a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F01AtanH3 = N3.frac (143749064862401660705365016635647259425863901525295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_665f1b71811d77e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10163633702475145601641 : Int) * (143749064862401660705365016635647259425863901525295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1461012840334791247315193945245903349750506110775052379218509870355009095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH3) = N3.frac (-1461012840334791247315193945245903349750506110775052379218509870355009095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1461012840334791247315193945245903349750506110775052379218509870355009095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217119951689746384164649198288613014719693809980928676082180548144010459293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH3)) = N3.frac (1217119951689746384164649198288613014719693809980928676082180548144010459293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217119951689746384164649198288613014719693809980928676082180548144010459293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217119951689746384164649198288613014719693809980928676082180548144010459293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH3)) = q11EdgeS003G025082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F01AtanDown ^ 2) 2 3 q11EdgeS003G025082F01AtanH3 q11EdgeS003G025082F01AtanH2 q11EdgeS003G025082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8612467bf5311138 : q11EdgeS003G025082F01AtanH1 = N3.frac (2454694665127702317776606713516824647848358269893252586915031273607365507739821928368243841187245467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanH1_exact : hsum (-q11EdgeS003G025082F01AtanDown ^ 2) 1 5 = q11EdgeS003G025082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100814848621 : Int) * (100814848621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01AtanDown ^ 2) = (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) := pow_two q11EdgeS003G025082F01AtanDown
  have hBridge8 : (q11EdgeS003G025082F01AtanDown ^ 2) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F01AtanDown ^ 2)) = N3.frac (-10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F01AtanH1 = N3.frac (2454694665127702317776606713516824647848358269893252586915031273607365507739821928368243841187245467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8612467bf5311138
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F01AtanH2 = N3.frac (1217119951689746384164649198288613014719693809980928676082180548144010459293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a03f0ce9b65944a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10163633702475145601641 : Int) * (1217119951689746384164649198288613014719693809980928676082180548144010459293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12370361360948827389643357109008044517765453428681362373801783427298275536817906908277369224499813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH2) = N3.frac (-12370361360948827389643357109008044517765453428681362373801783427298275536817906908277369224499813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12370361360948827389643357109008044517765453428681362373801783427298275536817906908277369224499813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454694665127702317776606713516824647848358269893252586915031273607365507739821928368243841187245467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH2)) = N3.frac (2454694665127702317776606713516824647848358269893252586915031273607365507739821928368243841187245467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454694665127702317776606713516824647848358269893252586915031273607365507739821928368243841187245467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454694665127702317776606713516824647848358269893252586915031273607365507739821928368243841187245467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH2)) = q11EdgeS003G025082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F01AtanDown ^ 2) 1 4 q11EdgeS003G025082F01AtanH2 q11EdgeS003G025082F01AtanH1 q11EdgeS003G025082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a38016a6665c6c1c : q11EdgeS003G025082F01AtanH0 = N3.frac (8922547210143360406373475042149861170651205324881724191877183826993268084919813441224495007012584228179137055448416799536493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanH0_exact : hsum (-q11EdgeS003G025082F01AtanDown ^ 2) 0 6 = q11EdgeS003G025082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100814848621 : Int) * (100814848621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G025082F01AtanDown ^ 2) = (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) := pow_two q11EdgeS003G025082F01AtanDown
  have hBridge8 : (q11EdgeS003G025082F01AtanDown ^ 2) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G025082F01AtanDown ^ 2)) = N3.frac (-10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G025082F01AtanH0 = N3.frac (8922547210143360406373475042149861170651205324881724191877183826993268084919813441224495007012584228179137055448416799536493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a38016a6665c6c1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G025082F01AtanH1 = N3.frac (2454694665127702317776606713516824647848358269893252586915031273607365507739821928368243841187245467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8612467bf5311138
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10163633702475145601641 : Int) * (2454694665127702317776606713516824647848358269893252586915031273607365507739821928368243841187245467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-24948617427777856784284888840574973901225247271535280081050843420075925368541298167226142103093357746267435437153265011347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH1) = N3.frac (-24948617427777856784284888840574973901225247271535280081050843420075925368541298167226142103093357746267435437153265011347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-24948617427777856784284888840574973901225247271535280081050843420075925368541298167226142103093357746267435437153265011347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8922547210143360406373475042149861170651205324881724191877183826993268084919813441224495007012584228179137055448416799536493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH1)) = N3.frac (8922547210143360406373475042149861170651205324881724191877183826993268084919813441224495007012584228179137055448416799536493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8922547210143360406373475042149861170651205324881724191877183826993268084919813441224495007012584228179137055448416799536493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8922547210143360406373475042149861170651205324881724191877183826993268084919813441224495007012584228179137055448416799536493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G025082F01AtanDown ^ 2)) * q11EdgeS003G025082F01AtanH1)) = q11EdgeS003G025082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G025082F01AtanDown ^ 2) 0 5 q11EdgeS003G025082F01AtanH1 q11EdgeS003G025082F01AtanH0 q11EdgeS003G025082F01AtanH1_exact hBridge33
theorem q11EdgeS003G025082F01AtanP0_exact : (q11EdgeS003G025082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G025082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G025082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G025082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c76cc4f0bc78c98f : q11EdgeS003G025082F01AtanP1 = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanP1_exact : (q11EdgeS003G025082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G025082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G025082F01AtanP1 = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c76cc4f0bc78c98f
  have hBridge2 : q11EdgeS003G025082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100814848621 : Int) * (100814848621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F01AtanDown ^ 2) = (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) := pow_two q11EdgeS003G025082F01AtanDown
  have hBridge10 : (q11EdgeS003G025082F01AtanDown ^ 2) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10163633702475145601641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F01AtanP0 * (q11EdgeS003G025082F01AtanDown ^ 2)) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10163633702475145601641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10163633702475145601641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F01AtanP0 * (q11EdgeS003G025082F01AtanDown ^ 2)) = q11EdgeS003G025082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F01AtanDown ^ 2) 0 q11EdgeS003G025082F01AtanP0 q11EdgeS003G025082F01AtanP1 q11EdgeS003G025082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e584e18514319503 : q11EdgeS003G025082F01AtanP2 = N3.frac (103299450038088636504616831552722787861892881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanP2_exact : (q11EdgeS003G025082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G025082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G025082F01AtanP2 = N3.frac (103299450038088636504616831552722787861892881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e584e18514319503
  have hBridge2 : q11EdgeS003G025082F01AtanP1 = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c76cc4f0bc78c98f
  have hBridge3 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100814848621 : Int) * (100814848621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F01AtanDown ^ 2) = (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) := pow_two q11EdgeS003G025082F01AtanDown
  have hBridge10 : (q11EdgeS003G025082F01AtanDown ^ 2) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10163633702475145601641 : Int) * (10163633702475145601641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (103299450038088636504616831552722787861892881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F01AtanP1 * (q11EdgeS003G025082F01AtanDown ^ 2)) = N3.frac (103299450038088636504616831552722787861892881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103299450038088636504616831552722787861892881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (103299450038088636504616831552722787861892881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F01AtanP1 * (q11EdgeS003G025082F01AtanDown ^ 2)) = q11EdgeS003G025082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F01AtanDown ^ 2) 1 q11EdgeS003G025082F01AtanP1 q11EdgeS003G025082F01AtanP2 q11EdgeS003G025082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_86596212a23eea35 : q11EdgeS003G025082F01AtanP3 = N3.frac (1049897771854265128979083153323381836278824628095805366959839817721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanP3_exact : (q11EdgeS003G025082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G025082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G025082F01AtanP3 = N3.frac (1049897771854265128979083153323381836278824628095805366959839817721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86596212a23eea35
  have hBridge2 : q11EdgeS003G025082F01AtanP2 = N3.frac (103299450038088636504616831552722787861892881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e584e18514319503
  have hBridge3 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100814848621 : Int) * (100814848621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F01AtanDown ^ 2) = (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) := pow_two q11EdgeS003G025082F01AtanDown
  have hBridge10 : (q11EdgeS003G025082F01AtanDown ^ 2) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103299450038088636504616831552722787861892881 : Int) * (10163633702475145601641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1049897771854265128979083153323381836278824628095805366959839817721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F01AtanP2 * (q11EdgeS003G025082F01AtanDown ^ 2)) = N3.frac (1049897771854265128979083153323381836278824628095805366959839817721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1049897771854265128979083153323381836278824628095805366959839817721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1049897771854265128979083153323381836278824628095805366959839817721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F01AtanP2 * (q11EdgeS003G025082F01AtanDown ^ 2)) = q11EdgeS003G025082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F01AtanDown ^ 2) 2 q11EdgeS003G025082F01AtanP2 q11EdgeS003G025082F01AtanP3 q11EdgeS003G025082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_08b8f75894a19136 : q11EdgeS003G025082F01AtanP4 = N3.frac (10670776378171570405804426551058649864808513970293617001010414765183262306418032318480161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanP4_exact : (q11EdgeS003G025082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G025082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G025082F01AtanP4 = N3.frac (10670776378171570405804426551058649864808513970293617001010414765183262306418032318480161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08b8f75894a19136
  have hBridge2 : q11EdgeS003G025082F01AtanP3 = N3.frac (1049897771854265128979083153323381836278824628095805366959839817721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_86596212a23eea35
  have hBridge3 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100814848621 : Int) * (100814848621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F01AtanDown ^ 2) = (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) := pow_two q11EdgeS003G025082F01AtanDown
  have hBridge10 : (q11EdgeS003G025082F01AtanDown ^ 2) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1049897771854265128979083153323381836278824628095805366959839817721 : Int) * (10163633702475145601641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10670776378171570405804426551058649864808513970293617001010414765183262306418032318480161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F01AtanP3 * (q11EdgeS003G025082F01AtanDown ^ 2)) = N3.frac (10670776378171570405804426551058649864808513970293617001010414765183262306418032318480161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10670776378171570405804426551058649864808513970293617001010414765183262306418032318480161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10670776378171570405804426551058649864808513970293617001010414765183262306418032318480161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F01AtanP3 * (q11EdgeS003G025082F01AtanDown ^ 2)) = q11EdgeS003G025082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F01AtanDown ^ 2) 3 q11EdgeS003G025082F01AtanP3 q11EdgeS003G025082F01AtanP4 q11EdgeS003G025082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6218f9f33a1e5156 : q11EdgeS003G025082F01AtanP5 = N3.frac (108453862428760242576882587875111052316769313160505637270623933811782140612326515080836275019601660221067544201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanP5_exact : (q11EdgeS003G025082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G025082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G025082F01AtanP5 = N3.frac (108453862428760242576882587875111052316769313160505637270623933811782140612326515080836275019601660221067544201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6218f9f33a1e5156
  have hBridge2 : q11EdgeS003G025082F01AtanP4 = N3.frac (10670776378171570405804426551058649864808513970293617001010414765183262306418032318480161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08b8f75894a19136
  have hBridge3 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100814848621 : Int) * (100814848621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F01AtanDown ^ 2) = (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) := pow_two q11EdgeS003G025082F01AtanDown
  have hBridge10 : (q11EdgeS003G025082F01AtanDown ^ 2) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10670776378171570405804426551058649864808513970293617001010414765183262306418032318480161 : Int) * (10163633702475145601641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (108453862428760242576882587875111052316769313160505637270623933811782140612326515080836275019601660221067544201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F01AtanP4 * (q11EdgeS003G025082F01AtanDown ^ 2)) = N3.frac (108453862428760242576882587875111052316769313160505637270623933811782140612326515080836275019601660221067544201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (108453862428760242576882587875111052316769313160505637270623933811782140612326515080836275019601660221067544201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (108453862428760242576882587875111052316769313160505637270623933811782140612326515080836275019601660221067544201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F01AtanP4 * (q11EdgeS003G025082F01AtanDown ^ 2)) = q11EdgeS003G025082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F01AtanDown ^ 2) 4 q11EdgeS003G025082F01AtanP4 q11EdgeS003G025082F01AtanP5 q11EdgeS003G025082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_70acea04c1140fa5 : q11EdgeS003G025082F01AtanP6 = N3.frac (1102285331344550551246102727185389239733538463720247212539755498477969011175598072959461561282184956081600832573559857454682505633841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanP6_exact : (q11EdgeS003G025082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G025082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G025082F01AtanP6 = N3.frac (1102285331344550551246102727185389239733538463720247212539755498477969011175598072959461561282184956081600832573559857454682505633841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_70acea04c1140fa5
  have hBridge2 : q11EdgeS003G025082F01AtanP5 = N3.frac (108453862428760242576882587875111052316769313160505637270623933811782140612326515080836275019601660221067544201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6218f9f33a1e5156
  have hBridge3 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100814848621 : Int) * (100814848621 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10163633702475145601641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G025082F01AtanDown ^ 2) = (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanDown) := pow_two q11EdgeS003G025082F01AtanDown
  have hBridge10 : (q11EdgeS003G025082F01AtanDown ^ 2) = N3.frac (10163633702475145601641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (108453862428760242576882587875111052316769313160505637270623933811782140612326515080836275019601660221067544201 : Int) * (10163633702475145601641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1102285331344550551246102727185389239733538463720247212539755498477969011175598072959461561282184956081600832573559857454682505633841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G025082F01AtanP5 * (q11EdgeS003G025082F01AtanDown ^ 2)) = N3.frac (1102285331344550551246102727185389239733538463720247212539755498477969011175598072959461561282184956081600832573559857454682505633841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1102285331344550551246102727185389239733538463720247212539755498477969011175598072959461561282184956081600832573559857454682505633841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1102285331344550551246102727185389239733538463720247212539755498477969011175598072959461561282184956081600832573559857454682505633841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G025082F01AtanP5 * (q11EdgeS003G025082F01AtanDown ^ 2)) = q11EdgeS003G025082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G025082F01AtanDown ^ 2) 5 q11EdgeS003G025082F01AtanP5 q11EdgeS003G025082F01AtanP6 q11EdgeS003G025082F01AtanP5_exact hBridge19
def q11EdgeS003G025082F01AtanSeries : QI := ⟨((14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699 : Rat) / (45045 * 2 ^ 520)), ((14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G025082F01AtanShifted : QI := ⟨((14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699 : Rat) / (45045 * 2 ^ 520)), ((14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G025082F01AtanPositive : QI := ⟨((4362633275585141799330728831492583146201672493746971076263460297610409224034756174916269887740424568324830118993430630523970261992124776923045465895059808369686878813372561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4362633275587838585685799809255134401205286525218277179412858578840511519182079327640461575117383822480511445720088346926502289268065326371927158262985901080715807432012187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G025082F01AtanValue : QI := ⟨((813287541573 : Rat) / 549755813888), ((406643770787 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c03d50412bee2b6a : q11EdgeS003G025082F01AtanSeries.lo = N3.frac (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c42c7a4151778b0 : q11EdgeS003G025082F01AtanSeries.hi = N3.frac (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanSeries_exact : atser q11EdgeS003G025082F01AtanRatio = q11EdgeS003G025082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G025082F01AtanRatio q11EdgeS003G025082F01AtanDown q11EdgeS003G025082F01AtanUp q11EdgeS003G025082F01AtanH0 q11EdgeS003G025082F01AtanP6 q11EdgeS003G025082F01AtanSeries
    q11EdgeS003G025082F01AtanDown_exact q11EdgeS003G025082F01AtanUp_exact q11EdgeS003G025082F01AtanH0_exact q11EdgeS003G025082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F01AtanDown = N3.frac (100814848621) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G025082F01AtanUp = N3.frac (50407424311) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G025082F01AtanH0 = N3.frac (8922547210143360406373475042149861170651205324881724191877183826993268084919813441224495007012584228179137055448416799536493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a38016a6665c6c1c
  have hBridge7 : q11EdgeS003G025082F01AtanP6 = N3.frac (1102285331344550551246102727185389239733538463720247212539755498477969011175598072959461561282184956081600832573559857454682505633841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_70acea04c1140fa5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (100814848621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100814848621 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G025082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (100814848621 : Int) * (8922547210143360406373475042149861170651205324881724191877183826993268084919813441224495007012584228179137055448416799536493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (899525246304328755076786929964059848315367112819140149133571845342115775567261565000608545009144012405891824715443822919384844760226153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanH0) = N3.frac (899525246304328755076786929964059848315367112819140149133571845342115775567261565000608545009144012405891824715443822919384844760226153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (100814848621 : Int) * (1102285331344550551246102727185389239733538463720247212539755498477969011175598072959461561282184956081600832573559857454682505633841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (111126728816649690217157949357410277606698958596637623224892663523408841765196976974547430770331791011490121259251002876376155173092660069783261 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanP6) = N3.frac (111126728816649690217157949357410277606698958596637623224892663523408841765196976974547430770331791011490121259251002876376155173092660069783261) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (111126728816649690217157949357410277606698958596637623224892663523408841765196976974547430770331791011490121259251002876376155173092660069783261 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (111126728816649690217157949357410277606698958596637623224892663523408841765196976974547430770331791011490121259251002876376155173092660069783261 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanP6) / (13 : Rat)) = N3.frac (111126728816649690217157949357410277606698958596637623224892663523408841765196976974547430770331791011490121259251002876376155173092660069783261) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((899525246304328755076786929964059848315367112819140149133571845342115775567261565000608545009144012405891824715443822919384844760226153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (111126728816649690217157949357410277606698958596637623224892663523408841765196976974547430770331791011490121259251002876376155173092660069783261 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanH0) - ((q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanP6) / (13 : Rat))) = N3.frac (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((899525246304328755076786929964059848315367112819140149133571845342115775567261565000608545009144012405891824715443822919384844760226153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (111126728816649690217157949357410277606698958596637623224892663523408841765196976974547430770331791011490121259251002876376155173092660069783261 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14136970843483038756233455888704953220938089406611195457099341532883588200344027787431948869430079998523588056451577817515509265038003458328552784931947914671429 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanH0) + ((q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanP6) / (13 : Rat))) = N3.frac (14136970843483038756233455888704953220938089406611195457099341532883588200344027787431948869430079998523588056451577817515509265038003458328552784931947914671429) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50407424311 : Int) * 1099511627776 - (100814848621 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G025082F01AtanUp - q11EdgeS003G025082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14136970843483038756233455888704953220938089406611195457099341532883588200344027787431948869430079998523588056451577817515509265038003458328552784931947914671429 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanH0) + ((q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G025082F01AtanUp - q11EdgeS003G025082F01AtanDown)) = N3.frac (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G025082F01AtanSeries.lo = N3.frac (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c03d50412bee2b6a
  have hBridge52 : q11EdgeS003G025082F01AtanSeries.hi = N3.frac (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c42c7a4151778b0
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanH0) - ((q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanP6) / (13 : Rat))) = q11EdgeS003G025082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanH0) + ((q11EdgeS003G025082F01AtanDown * q11EdgeS003G025082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G025082F01AtanUp - q11EdgeS003G025082F01AtanDown)) = q11EdgeS003G025082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d949119510f52475 : q11EdgeS003G025082F01AtanShifted.lo = N3.frac (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6990fff9a4f1b95d : q11EdgeS003G025082F01AtanShifted.hi = N3.frac (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanShifted_exact : atanS q11EdgeS003G025082F01AtanReduced = q11EdgeS003G025082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G025082F01AtanReduced q11EdgeS003G025082F01AtanRatio q11EdgeS003G025082F01AtanIndex q11EdgeS003G025082F01AtanSeries q11EdgeS003G025082F01AtanShifted
    q11EdgeS003G025082F01AtanIndex_exact q11EdgeS003G025082F01AtanRatio_exact q11EdgeS003G025082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F01AtanSeries.lo = N3.frac (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c03d50412bee2b6a
  have hBridge5 : q11EdgeS003G025082F01AtanSeries.hi = N3.frac (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c42c7a4151778b0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G025082F01AtanSeries.lo) = N3.frac (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G025082F01AtanSeries.hi) = N3.frac (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G025082F01AtanShifted.lo = N3.frac (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d949119510f52475
  have hBridge17 : q11EdgeS003G025082F01AtanShifted.hi = N3.frac (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6990fff9a4f1b95d
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G025082F01AtanSeries.lo) = q11EdgeS003G025082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G025082F01AtanSeries.hi) = q11EdgeS003G025082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G025082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_565cc25534e88835 : q11EdgeS003G025082F01AtanPositive.lo = N3.frac (4362633275585141799330728831492583146201672493746971076263460297610409224034756174916269887740424568324830118993430630523970261992124776923045465895059808369686878813372561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6f199a8b2854d29 : q11EdgeS003G025082F01AtanPositive.hi = N3.frac (4362633275587838585685799809255134401205286525218277179412858578840511519182079327640461575117383822480511445720088346926502289268065326371927158262985901080715807432012187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G025082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G025082F01AtanPositive_exact : atanP q11EdgeS003G025082F01AtanMagnitude = q11EdgeS003G025082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G025082F01AtanMagnitude q11EdgeS003G025082F01AtanReduced q11EdgeS003G025082F01AtanShifted q11EdgeS003G025082F01AtanPositive
    q11EdgeS003G025082F01AtanReduced_exact q11EdgeS003G025082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F01AtanMagnitude = N3.frac (19699961034418432763461) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (1 : Int) * 1806300669650000000000 < (19699961034418432763461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17893660364768432763460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G025082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G025082F01AtanShifted.lo = N3.frac (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d949119510f52475
  have hBridge24 : q11EdgeS003G025082F01AtanShifted.hi = N3.frac (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6990fff9a4f1b95d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14136970843623657919682439758767537268154122582853641060435685158374038925590352657407085211788399186936083052292472221627873026366328912393026325743569755649349 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4362633275585141799330728831492583146201672493746971076263460297610409224034756174916269887740424568324830118993430630523970261992124776923045465895059808369686878813372561807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082F01AtanShifted.hi) = N3.frac (4362633275585141799330728831492583146201672493746971076263460297610409224034756174916269887740424568324830118993430630523970261992124776923045465895059808369686878813372561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14136970843482268648002756506351748316349042553387381033316266834154639694185810564158516054379646384828349657139868190975182655588070171573203252797664316672699 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4362633275587838585685799809255134401205286525218277179412858578840511519182079327640461575117383822480511445720088346926502289268065326371927158262985901080715807432012187249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082F01AtanShifted.lo) = N3.frac (4362633275587838585685799809255134401205286525218277179412858578840511519182079327640461575117383822480511445720088346926502289268065326371927158262985901080715807432012187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G025082F01AtanPositive.lo = N3.frac (4362633275585141799330728831492583146201672493746971076263460297610409224034756174916269887740424568324830118993430630523970261992124776923045465895059808369686878813372561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_565cc25534e88835
  have hBridge46 : q11EdgeS003G025082F01AtanPositive.hi = N3.frac (4362633275587838585685799809255134401205286525218277179412858578840511519182079327640461575117383822480511445720088346926502289268065326371927158262985901080715807432012187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6f199a8b2854d29
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4362633275585141799330728831492583146201672493746971076263460297610409224034756174916269887740424568324830118993430630523970261992124776923045465895059808369686878813372561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4362633275585141799330728831492583146201672493746971076263460297610409224034756174916269887740424568324830118993430630523970261992124776923045465895059808369686878813372561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G025082F01AtanShifted.hi) = q11EdgeS003G025082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4362633275587838585685799809255134401205286525218277179412858578840511519182079327640461575117383822480511445720088346926502289268065326371927158262985901080715807432012187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4362633275587838585685799809255134401205286525218277179412858578840511519182079327640461575117383822480511445720088346926502289268065326371927158262985901080715807432012187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G025082F01AtanShifted.lo) = q11EdgeS003G025082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G025082F01AtanValue_exact : atanI q11EdgeS003G025082F01AtanArgument = q11EdgeS003G025082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G025082F01AtanArgument q11EdgeS003G025082F01AtanMagnitude q11EdgeS003G025082F01AtanPositive q11EdgeS003G025082F01AtanValue
    q11EdgeS003G025082F01AtanMagnitude_exact q11EdgeS003G025082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F01AtanArgument = N3.frac (19699961034418432763461) (1806300669650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1806300669650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1806300669649999999999 rfl
  have hInt7 : (0 : Int) * 1806300669650000000000 ≤ (19699961034418432763461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19699961034418432763461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G025082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G025082F01AtanPositive.lo = N3.frac (4362633275585141799330728831492583146201672493746971076263460297610409224034756174916269887740424568324830118993430630523970261992124776923045465895059808369686878813372561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_565cc25534e88835
  have hBridge10 : q11EdgeS003G025082F01AtanPositive.hi = N3.frac (4362633275587838585685799809255134401205286525218277179412858578840511519182079327640461575117383822480511445720088346926502289268065326371927158262985901080715807432012187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c6f199a8b2854d29
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1626575083146 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4362633275585141799330728831492583146201672493746971076263460297610409224034756174916269887740424568324830118993430630523970261992124776923045465895059808369686878813372561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 972654745808460820533525290215124269078770403397783882033977923225822571387160069488173437725993318137283108339339169648255203271420108846614045866211293120112748749737951232 rfl
  have hInt13 : (4362633275585141799330728831492583146201672493746971076263460297610409224034756174916269887740424568324830118993430630523970261992124776923045465895059808369686878813372561807 : Int) * 1099511627776 < ((1626575083146 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1976342852845173390161357307656859807153202415882413186811519270291984365793811237006164588450413737039950705391179698323948623150768041755129624639057545279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G025082F01AtanPositive.lo) = N3.frac (1626575083146) 1099511627776 := root129_rdn_cert (1626575083146 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1626575083148 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4362633275587838585685799809255134401205286525218277179412858578840511519182079327640461575117383822480511445720088346926502289268065326371927158262985901080715807432012187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 988805102183023281557271495998468698696263294675851123434882878134881015074439724682416665489654330514768868347784459818676022792961236548964465327848548025878453218101428223 rfl
  have hInt17 : (4362633275587838585685799809255134401205286525218277179412858578840511519182079327640461575117383822480511445720088346926502289268065326371927158262985901080715807432012187249 : Int) * 1099511627776 ≤ (1626575083148 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1960192496470610929137611101873515377535709524604345945410614315382925922106531581811921360686752724662464945382734408153527803629226914052779205177420290374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G025082F01AtanPositive.hi) = N3.frac (1626575083148) 1099511627776 := root129_rup_cert (1626575083148 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G025082F01AtanValue.lo = N3.frac (813287541573) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G025082F01AtanValue.hi = N3.frac (406643770787) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1626575083146 : Int) * 549755813888 = (813287541573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G025082F01AtanPositive.lo) = q11EdgeS003G025082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1626575083148 : Int) * 274877906944 = (406643770787 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G025082F01AtanPositive.hi) = q11EdgeS003G025082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G025082F01 : EV := ⟨⟨((2056061670497 : Rat) / 1099511627776), ((1028030835251 : Rat) / 549755813888)⟩, ⟨((2970402314375 : Rat) / 2199023255552), ((2970402314377 : Rat) / 2199023255552)⟩, ⟨((813287541573 : Rat) / 549755813888), ((406643770787 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G025082F01AtU_exact : edge q11EdgeS003G025082F01U q11EdgeS003G025082Y = q11EdgeS003G025082F01 := by
  refine q11Edge082_exact q11EdgeS003G025082F01U q11EdgeS003G025082Y q11EdgeS003G025082F01LogArgument q11EdgeS003G025082F01AtanArgument q11EdgeS003G025082F01LogValue q11EdgeS003G025082F01AtanValue q11EdgeS003G025082F01
    q11EdgeS003G025082F01LogArgument_exact q11EdgeS003G025082F01AtanArgument_exact q11EdgeS003G025082F01LogValue_exact q11EdgeS003G025082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G025082F01U = N3.frac (19699961034418432763461) (5124434015719686445000) := rfl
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
  have hInt18 : (0 : Int) * 5124434015719686445000 ≤ (19699961034418432763461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19699961034418432763461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G025082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1024886803143937289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1024886803143937288 rfl
  have hInt22 : (0 : Int) * 1024886803143937289 ≤ (361260133930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361260133930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G025082F01LogValue.lo = N3.frac (2970402314375) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G025082F01LogValue.hi = N3.frac (2970402314377) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2970402314375 : Int) * (2199023255552 : Int) = (2970402314375 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.lo) = N3.frac (2970402314375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2970402314377 : Int) * (2199023255552 : Int) = (2970402314377 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.hi) = N3.frac (2970402314377) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G025082F01AtanValue.lo = N3.frac (813287541573) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G025082F01AtanValue.hi = N3.frac (406643770787) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2970402314375 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (771379058823 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.lo) - (1 : Rat)) = N3.frac (771379058823) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19699961034418432763461 : Int) * (771379058823 : Int) * (11268749572109313630540545392640000 : Int) = (15196137401579464174241253164066403 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.lo) - (1 : Rat))) = N3.frac (15196137401579464174241253164066403) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (361260133930000000 : Int) * (813287541573 : Int) * (4401855301605200636929900544 : Int) = (2295377860877050178686640625 : Int) * 1024886803143937289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G025082Y * q11EdgeS003G025082F01AtanValue.lo) = N3.frac (2295377860877050178686640625) (4401855301605200636929900544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4401855301605200636929900544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11268749572109313630540545392640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15196137401579464174241253164066403 : Int) * 4401855301605200636929900544 + (2295377860877050178686640625 : Int) * 11268749572109313630540545392640000) * (11268749572109313630540545392640000 : Int) = (21072304725424712631679053164066403 : Int) * 11268749572109313630540545392640000 * 4401855301605200636929900544 := rfl
  have hBridge57 : ((q11EdgeS003G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F01AtanValue.lo)) = N3.frac (21072304725424712631679053164066403) (11268749572109313630540545392640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2970402314377 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (771379058825 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.hi) - (1 : Rat)) = N3.frac (771379058825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5124434015719686445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (450749982884372545221621815705600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19699961034418432763461 : Int) * (771379058825 : Int) * (450749982884372545221621815705600 : Int) = (607845496064754563852403601183733 : Int) * 5124434015719686445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.hi) - (1 : Rat))) = N3.frac (607845496064754563852403601183733) (450749982884372545221621815705600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1024886803143937289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2200927650802600318464950272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (361260133930000000 : Int) * (406643770787 : Int) * (2200927650802600318464950272 : Int) = (1147688930439936261741484375 : Int) * 1024886803143937289 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G025082Y * q11EdgeS003G025082F01AtanValue.hi) = N3.frac (1147688930439936261741484375) (2200927650802600318464950272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (450749982884372545221621815705600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2200927650802600318464950272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450749982884372545221621815705600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((607845496064754563852403601183733 : Int) * 2200927650802600318464950272 + (1147688930439936261741484375 : Int) * 450749982884372545221621815705600) * (450749982884372545221621815705600 : Int) = (842892189018853510257059601183733 : Int) * 450749982884372545221621815705600 * 2200927650802600318464950272 := rfl
  have hBridge77 : ((q11EdgeS003G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F01AtanValue.hi)) = N3.frac (842892189018853510257059601183733) (450749982884372545221621815705600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11268749572109313630540545392640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2056061670497 : Int) * 11268749572109313630540545392640000 ≤ (21072304725424712631679053164066403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193175493178851344238784941129728 rfl
  have hInt80 : (21072304725424712631679053164066403 : Int) * 1099511627776 < ((2056061670497 : Int)+1) * 11268749572109313630540545392640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11075574078930462286301760451510271 rfl
  have hBridge81 : (rdn ((q11EdgeS003G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F01AtanValue.lo))) = N3.frac (2056061670497) 1099511627776 := root129_rdn_cert (2056061670497 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (450749982884372545221621815705600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2056061670502 : Int)-1) * 450749982884372545221621815705600 < (842892189018853510257059601183733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255321760442198628854953261662207 rfl
  have hInt84 : (842892189018853510257059601183733 : Int) * 1099511627776 ≤ (2056061670502 : Int) * 450749982884372545221621815705600 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 195428222442173916366668554043392 rfl
  have hBridge85 : (rup ((q11EdgeS003G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F01AtanValue.hi))) = N3.frac (2056061670502) 1099511627776 := root129_rup_cert (2056061670502 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G025082F01.g.lo = N3.frac (2056061670497) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2056061670497 : Int) * 1099511627776 = (2056061670497 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F01AtanValue.lo))) = q11EdgeS003G025082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G025082F01.g.hi = N3.frac (1028030835251) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2056061670502 : Int) * 549755813888 = (1028030835251 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G025082Y * q11EdgeS003G025082F01AtanValue.hi))) = q11EdgeS003G025082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G025082F01.l.lo = N3.frac (2970402314375) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2970402314375 : Int) * 2199023255552 = (2970402314375 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.lo) = q11EdgeS003G025082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G025082F01.l.hi = N3.frac (2970402314377) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2970402314377 : Int) * 2199023255552 = (2970402314377 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G025082F01LogValue.hi) = q11EdgeS003G025082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G025082F01.a.lo = N3.frac (813287541573) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (813287541573 : Int) * 549755813888 = (813287541573 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G025082F01AtanValue.lo = q11EdgeS003G025082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G025082F01.a.hi = N3.frac (406643770787) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (406643770787 : Int) * 274877906944 = (406643770787 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G025082F01AtanValue.hi = q11EdgeS003G025082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G025082F01_exact : edge (q11EdgeS003G025082X + frequencyEdge 1) q11EdgeS003G025082Y = q11EdgeS003G025082F01 := by
  rw [q11EdgeS003G025082F01U_exact]
  exact q11EdgeS003G025082F01AtU_exact

end Li2Lean.P0.Q11Data
end
