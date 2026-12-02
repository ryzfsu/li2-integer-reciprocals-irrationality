/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G003.Coordinates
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
def q11EdgeS004G003082P03U : Rat := ((86171997270979490271 : Rat) / 53738393613287551250)
def q11EdgeS004G003082P03LogArgument : Rat := ((8405838611041759094324416521530983653441 : Rat) / 2887814948136624278281903018221376562500)
def q11EdgeS004G003082P03AtanArgument : Rat := ((28723999090326496757 : Rat) / 10436184367500000000)
theorem q11EdgeS004G003082P03U_exact : q11EdgeS004G003082X - pinnedEdge 3 = q11EdgeS004G003082P03U := by
  have hBridge1 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (214953574453150205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (53738393613287551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((479033973117136839209 : Int) * 32 - (20 : Int) * 214953574453150205000) * (53738393613287551250 : Int) = (86171997270979490271 : Int) * 214953574453150205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G003082X - pinnedEdge 3) = N3.frac (86171997270979490271) (53738393613287551250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082P03U = N3.frac (86171997270979490271) (53738393613287551250) := rfl
  have hInt9 : (53738393613287551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (53738393613287551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (86171997270979490271 : Int) * 53738393613287551250 = (86171997270979490271 : Int) * 53738393613287551250 := rfl
  have hBridge12 : (q11EdgeS004G003082X - pinnedEdge 3) = q11EdgeS004G003082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G003082P03LogArgument_exact : q11EdgeS004G003082P03U ^ 2 + q11EdgeS004G003082Y ^ 2 = q11EdgeS004G003082P03LogArgument := by
  have hBridge1 : q11EdgeS004G003082P03U = N3.frac (86171997270979490271) (53738393613287551250) := rfl
  have hInt2 : (53738393613287551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (53738393613287551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2887814948136624278281903018221376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (86171997270979490271 : Int) * (86171997270979490271 : Int) * (2887814948136624278281903018221376562500 : Int) = (7425613113669696718818166521530983653441 : Int) * 53738393613287551250 * 53738393613287551250 := rfl
  have hBridge6 : (q11EdgeS004G003082P03U * q11EdgeS004G003082P03U) = N3.frac (7425613113669696718818166521530983653441) (2887814948136624278281903018221376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03U ^ 2) = (q11EdgeS004G003082P03U * q11EdgeS004G003082P03U) := pow_two q11EdgeS004G003082P03U
  have hBridge8 : (q11EdgeS004G003082P03U ^ 2) = N3.frac (7425613113669696718818166521530983653441) (2887814948136624278281903018221376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt10 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25046842482000000 : Int) * (25046842482000000 : Int) * (1848201566807439538100417931661681 : Int) = (627344318318119920324000000000000 : Int) * 42990714890630041 * 42990714890630041 := rfl
  have hBridge14 : (q11EdgeS004G003082Y * q11EdgeS004G003082Y) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G003082Y ^ 2) = (q11EdgeS004G003082Y * q11EdgeS004G003082Y) := pow_two q11EdgeS004G003082Y
  have hBridge16 : (q11EdgeS004G003082Y ^ 2) = N3.frac (627344318318119920324000000000000) (1848201566807439538100417931661681) := hBridge15.trans hBridge14
  have hInt17 : (2887814948136624278281903018221376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1848201566807439538100417931661681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2887814948136624278281903018221376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7425613113669696718818166521530983653441 : Int) * 1848201566807439538100417931661681 + (627344318318119920324000000000000 : Int) * 2887814948136624278281903018221376562500) * (2887814948136624278281903018221376562500 : Int) = (8405838611041759094324416521530983653441 : Int) * 2887814948136624278281903018221376562500 * 1848201566807439538100417931661681 := rfl
  have hBridge21 : ((q11EdgeS004G003082P03U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = N3.frac (8405838611041759094324416521530983653441) (2887814948136624278281903018221376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G003082P03LogArgument = N3.frac (8405838611041759094324416521530983653441) (2887814948136624278281903018221376562500) := rfl
  have hInt23 : (2887814948136624278281903018221376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2887814948136624278281903018221376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8405838611041759094324416521530983653441 : Int) * 2887814948136624278281903018221376562500 = (8405838611041759094324416521530983653441 : Int) * 2887814948136624278281903018221376562500 := rfl
  have hBridge26 : ((q11EdgeS004G003082P03U ^ 2) + (q11EdgeS004G003082Y ^ 2)) = q11EdgeS004G003082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G003082P03AtanArgument_exact : q11EdgeS004G003082P03U / q11EdgeS004G003082Y = q11EdgeS004G003082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G003082P03U = N3.frac (86171997270979490271) (53738393613287551250) := rfl
  have hBridge2 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
  have hInt3 : (53738393613287551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10436184367500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25046842482000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (86171997270979490271 : Int) * 42990714890630041 * (10436184367500000000 : Int) = (28723999090326496757 : Int) * 53738393613287551250 * (25046842482000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G003082P03U / q11EdgeS004G003082Y) = N3.frac (28723999090326496757) (10436184367500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G003082P03AtanArgument = N3.frac (28723999090326496757) (10436184367500000000) := rfl
  have hInt10 : (10436184367500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10436184367500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (28723999090326496757 : Int) * 10436184367500000000 = (28723999090326496757 : Int) * 10436184367500000000 := rfl
  have hBridge13 : (q11EdgeS004G003082P03U / q11EdgeS004G003082Y) = q11EdgeS004G003082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G003082P03LogK : Int := 2
def q11EdgeS004G003082P03LogDown : Rat := ((200028340199 : Rat) / 274877906944)
def q11EdgeS004G003082P03LogUp : Rat := ((800113360797 : Rat) / 1099511627776)
def q11EdgeS004G003082P03LogY : Rat := ((-74849566745 : Rat) / 474906247143)
theorem q11EdgeS004G003082P03LogK_exact : logRed q11EdgeS004G003082P03LogArgument = q11EdgeS004G003082P03LogK := by
  have hBridge1 : q11EdgeS004G003082P03LogArgument = N3.frac (8405838611041759094324416521530983653441) (2887814948136624278281903018221376562500) := rfl
  have hInt2 : (2887814948136624278281903018221376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (581131876897254335379779974092156093661 : Int) * 8405838611041759094324416521530983653441 + (-1691556023034686255895180504496442361047 : Int) * 2887814948136624278281903018221376562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G003082P03LogArgument.num = (8405838611041759094324416521530983653441 : Int) ∧ q11EdgeS004G003082P03LogArgument.den = (2887814948136624278281903018221376562500 : Nat) := N3.canonical hInt2 (581131876897254335379779974092156093661) (-1691556023034686255895180504496442361047) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8405838611041759094324416521530983653441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8405838611041759094324416521530983653441 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8405838611041759094324416521530983653441 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 131 ≤ 2887814948136624278281903018221376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2887814948136624278281903018221376562500 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2887814948136624278281903018221376562500 = 131 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (2887814948136624278281903018221376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5775629896273248556563806036442753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8405838611041759094324416521530983653441 : Int) * 1 * (5775629896273248556563806036442753125000 : Int) = (8405838611041759094324416521530983653441 : Int) * 2887814948136624278281903018221376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G003082P03LogArgument / pow2z (1 : Int)) = N3.frac (8405838611041759094324416521530983653441) (5775629896273248556563806036442753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (5775629896273248556563806036442753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5775629896273248556563806036442753124999 rfl
  have hInt41 : (4 : Int) * 5775629896273248556563806036442753125000 < (8405838611041759094324416521530983653441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2114996248032283056718025418821938460322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G003082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 131 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G003082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G003082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8405838611041759094324416521530983653441 : Int) - (Nat.log2 2887814948136624278281903018221376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G003082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G003082P03LogDown_exact : rdn (q11EdgeS004G003082P03LogArgument / pow2z q11EdgeS004G003082P03LogK) = q11EdgeS004G003082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G003082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P03LogArgument = N3.frac (8405838611041759094324416521530983653441) (2887814948136624278281903018221376562500) := rfl
  have hInt10 : (2887814948136624278281903018221376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8405838611041759094324416521530983653441 : Int) * 1 * (11551259792546497113127612072885506250000 : Int) = (8405838611041759094324416521530983653441 : Int) * 2887814948136624278281903018221376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P03LogArgument / pow2z q11EdgeS004G003082P03LogK) = N3.frac (8405838611041759094324416521530983653441) (11551259792546497113127612072885506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11551259792546497113127612072885506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (800113360796 : Int) * 11551259792546497113127612072885506250000 ≤ (8405838611041759094324416521530983653441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6791912629245226147393077407998398577216 rfl
  have hInt18 : (8405838611041759094324416521530983653441 : Int) * 1099511627776 < ((800113360796 : Int)+1) * 11551259792546497113127612072885506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4759347163301270965734534664887107672783 rfl
  have hBridge19 : (rdn (q11EdgeS004G003082P03LogArgument / pow2z q11EdgeS004G003082P03LogK)) = N3.frac (800113360796) 1099511627776 := root129_rdn_cert (800113360796 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P03LogDown = N3.frac (200028340199) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (800113360796 : Int) * 274877906944 = (200028340199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G003082P03LogArgument / pow2z q11EdgeS004G003082P03LogK)) = q11EdgeS004G003082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P03LogUp_exact : rup (q11EdgeS004G003082P03LogArgument / pow2z q11EdgeS004G003082P03LogK) = q11EdgeS004G003082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G003082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G003082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G003082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P03LogArgument = N3.frac (8405838611041759094324416521530983653441) (2887814948136624278281903018221376562500) := rfl
  have hInt10 : (2887814948136624278281903018221376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11551259792546497113127612072885506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8405838611041759094324416521530983653441 : Int) * 1 * (11551259792546497113127612072885506250000 : Int) = (8405838611041759094324416521530983653441 : Int) * 2887814948136624278281903018221376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P03LogArgument / pow2z q11EdgeS004G003082P03LogK) = N3.frac (8405838611041759094324416521530983653441) (11551259792546497113127612072885506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11551259792546497113127612072885506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((800113360797 : Int)-1) * 11551259792546497113127612072885506250000 < (8405838611041759094324416521530983653441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6791912629245226147393077407998398577215 rfl
  have hInt18 : (8405838611041759094324416521530983653441 : Int) * 1099511627776 ≤ (800113360797 : Int) * 11551259792546497113127612072885506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4759347163301270965734534664887107672784 rfl
  have hBridge19 : (rup (q11EdgeS004G003082P03LogArgument / pow2z q11EdgeS004G003082P03LogK)) = N3.frac (800113360797) 1099511627776 := root129_rup_cert (800113360797 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G003082P03LogUp = N3.frac (800113360797) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (800113360797 : Int) * 1099511627776 = (800113360797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G003082P03LogArgument / pow2z q11EdgeS004G003082P03LogK)) = q11EdgeS004G003082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G003082P03LogY_exact : logCoordinate q11EdgeS004G003082P03LogDown = q11EdgeS004G003082P03LogY := by
  have hBridge1 : q11EdgeS004G003082P03LogDown = N3.frac (200028340199) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((200028340199 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-74849566745 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G003082P03LogDown - (1 : Rat)) = N3.frac (-74849566745) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((200028340199 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (474906247143 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G003082P03LogDown + (1 : Rat)) = N3.frac (474906247143) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-74849566745 : Int) * 274877906944 * (474906247143 : Int) = (-74849566745 : Int) * 274877906944 * (474906247143 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G003082P03LogDown - (1 : Rat)) / (q11EdgeS004G003082P03LogDown + (1 : Rat))) = N3.frac (-74849566745) (474906247143) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G003082P03LogDown = ((q11EdgeS004G003082P03LogDown - (1 : Rat)) / (q11EdgeS004G003082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G003082P03LogDown = N3.frac (-74849566745) (474906247143) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt23 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-74849566745 : Int) * 474906247143 = (-74849566745 : Int) * 474906247143 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G003082P03LogDown = q11EdgeS004G003082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G003082P03LogH0 : Rat := ((1678190067869395604167653315188792231424029624619188193180837192447979508566582425392746756776234727142745779563997524 : Rat) / 1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599)
def q11EdgeS004G003082P03LogH1 : Rat := ((2496946717592620880011196724009516377825397741575238350503937313032243243760025639023101806237 : Rat) / 7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351)
def q11EdgeS004G003082P03LogH2 : Rat := ((33309011711346711557090837157856393319330595194745968078807242410945824 : Rat) / 163585294642521425798765570866691833494747825345661824179840656792420995)
def q11EdgeS004G003082P03LogH3 : Rat := ((21131896773794151090181372397544847819838450293 : Rat) / 145063613408296923065932804033282536427483265751)
def q11EdgeS004G003082P03LogH4 : Rat := ((31250833309964914090644 : Rat) / 275655042147770016920771)
def q11EdgeS004G003082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P03LogP1 : Rat := ((5602457641914209895025 : Rat) / 225535943575448195662449)
def q11EdgeS004G003082P03LogP2 : Rat := ((31387531629442929305557018004211621519750625 : Rat) / 50866461844467752243898515699982188097948677601)
def q11EdgeS004G003082P03LogP3 : Rat := ((175847316438196511857387626878531746743109262963231874845428140625 : Rat) / 11472215468436567523549793281560206504826470868397062994430383723104849)
def q11EdgeS004G003082P03LogP4 : Rat := ((985177141789280308816360002509950673541365731002384524218245913098126564166962187890625 : Rat) / 2587396940574693683669637253484429941245756785271889189234223584587328357303085419784639115201)
def q11EdgeS004G003082P03LogP5 : Rat := ((5519413206656552569395263253661956389412151711006039776861483711363868318605347668057152131880257607431640625 : Rat) / 583551010396741402798823597264899932491936550542277963327467618854168482411222409429346095474502670362726909420787249)
def q11EdgeS004G003082P03LogP6 : Rat := ((30922278698515217173383760920380186451733417949177622582205760178873054040620061961498441731970146525990478667857303460644775390625 : Rat) / 131611727754235252417179376708453359787376746015362257270610828375488397880390777965131903770710056791436887351592850788829403334956647312801)
theorem q11EdgeS004G003082P03LogH6_exact : hsum (q11EdgeS004G003082P03LogY ^ 2) 6 0 = q11EdgeS004G003082P03LogH6 := by
  have hBridge1 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt2 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge6 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge8 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G003082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G003082P03LogH5_exact : hsum (q11EdgeS004G003082P03LogY ^ 2) 5 1 = q11EdgeS004G003082P03LogH5 := by
  have hBridge1 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt2 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge6 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge8 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5602457641914209895025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 225535943575448195662449 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH6)) = q11EdgeS004G003082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P03LogY ^ 2) 5 0 q11EdgeS004G003082P03LogH6 q11EdgeS004G003082P03LogH5 q11EdgeS004G003082P03LogH6_exact hBridge32
theorem q11EdgeS004G003082P03LogH4_exact : hsum (q11EdgeS004G003082P03LogY ^ 2) 4 2 = q11EdgeS004G003082P03LogH4 := by
  have hBridge1 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt2 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge6 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge8 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P03LogH4 = N3.frac (31250833309964914090644) (275655042147770016920771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2480895379329930152286939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5602457641914209895025 : Int) * (1 : Int) * (2480895379329930152286939 : Int) = (5602457641914209895025 : Int) * 225535943575448195662449 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH5) = N3.frac (5602457641914209895025) (2480895379329930152286939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2480895379329930152286939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (275655042147770016920771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2480895379329930152286939 + (5602457641914209895025 : Int) * 9) * (275655042147770016920771 : Int) = (31250833309964914090644 : Int) * 9 * 2480895379329930152286939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH5)) = N3.frac (31250833309964914090644) (275655042147770016920771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (275655042147770016920771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (275655042147770016920771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31250833309964914090644 : Int) * 275655042147770016920771 = (31250833309964914090644 : Int) * 275655042147770016920771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH5)) = q11EdgeS004G003082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P03LogY ^ 2) 4 1 q11EdgeS004G003082P03LogH5 q11EdgeS004G003082P03LogH4 q11EdgeS004G003082P03LogH5_exact hBridge32
theorem q11EdgeS004G003082P03LogH3_exact : hsum (q11EdgeS004G003082P03LogY ^ 2) 3 3 = q11EdgeS004G003082P03LogH3 := by
  have hBridge1 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt2 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge6 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge8 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P03LogH3 = N3.frac (21131896773794151090181372397544847819838450293) (145063613408296923065932804033282536427483265751) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P03LogH4 = N3.frac (31250833309964914090644) (275655042147770016920771) := rfl
  have hInt19 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (275655042147770016920771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20723373344042417580847543433326076632497609393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5602457641914209895025 : Int) * (31250833309964914090644 : Int) * (20723373344042417580847543433326076632497609393 : Int) = (58360489964533358476261280602681598191548700 : Int) * 225535943575448195662449 * 275655042147770016920771 := rfl
  have hBridge23 : ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH4) = N3.frac (58360489964533358476261280602681598191548700) (20723373344042417580847543433326076632497609393) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20723373344042417580847543433326076632497609393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (145063613408296923065932804033282536427483265751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20723373344042417580847543433326076632497609393 + (58360489964533358476261280602681598191548700 : Int) * 7) * (145063613408296923065932804033282536427483265751 : Int) = (21131896773794151090181372397544847819838450293 : Int) * 7 * 20723373344042417580847543433326076632497609393 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH4)) = N3.frac (21131896773794151090181372397544847819838450293) (145063613408296923065932804033282536427483265751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (145063613408296923065932804033282536427483265751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (145063613408296923065932804033282536427483265751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21131896773794151090181372397544847819838450293 : Int) * 145063613408296923065932804033282536427483265751 = (21131896773794151090181372397544847819838450293 : Int) * 145063613408296923065932804033282536427483265751 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH4)) = q11EdgeS004G003082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P03LogY ^ 2) 3 2 q11EdgeS004G003082P03LogH4 q11EdgeS004G003082P03LogH3 q11EdgeS004G003082P03LogH4_exact hBridge32
theorem q11EdgeS004G003082P03LogH2_exact : hsum (q11EdgeS004G003082P03LogY ^ 2) 2 4 = q11EdgeS004G003082P03LogH2 := by
  have hBridge1 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt2 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge6 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge8 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P03LogH2 = N3.frac (33309011711346711557090837157856393319330595194745968078807242410945824) (163585294642521425798765570866691833494747825345661824179840656792420995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P03LogH3 = N3.frac (21131896773794151090181372397544847819838450293) (145063613408296923065932804033282536427483265751) := rfl
  have hInt19 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (145063613408296923065932804033282536427483265751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32717058928504285159753114173338366698949565069132364835968131358484199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5602457641914209895025 : Int) * (21131896773794151090181372397544847819838450293 : Int) * (32717058928504285159753114173338366698949565069132364835968131358484199 : Int) = (118390556568485279467544596903605324076206025122720648567822210492325 : Int) * 225535943575448195662449 * 145063613408296923065932804033282536427483265751 := rfl
  have hBridge23 : ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH3) = N3.frac (118390556568485279467544596903605324076206025122720648567822210492325) (32717058928504285159753114173338366698949565069132364835968131358484199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32717058928504285159753114173338366698949565069132364835968131358484199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (163585294642521425798765570866691833494747825345661824179840656792420995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32717058928504285159753114173338366698949565069132364835968131358484199 + (118390556568485279467544596903605324076206025122720648567822210492325 : Int) * 5) * (163585294642521425798765570866691833494747825345661824179840656792420995 : Int) = (33309011711346711557090837157856393319330595194745968078807242410945824 : Int) * 5 * 32717058928504285159753114173338366698949565069132364835968131358484199 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH3)) = N3.frac (33309011711346711557090837157856393319330595194745968078807242410945824) (163585294642521425798765570866691833494747825345661824179840656792420995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (163585294642521425798765570866691833494747825345661824179840656792420995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (163585294642521425798765570866691833494747825345661824179840656792420995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33309011711346711557090837157856393319330595194745968078807242410945824 : Int) * 163585294642521425798765570866691833494747825345661824179840656792420995 = (33309011711346711557090837157856393319330595194745968078807242410945824 : Int) * 163585294642521425798765570866691833494747825345661824179840656792420995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH3)) = q11EdgeS004G003082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P03LogY ^ 2) 2 3 q11EdgeS004G003082P03LogH3 q11EdgeS004G003082P03LogH2 q11EdgeS004G003082P03LogH3_exact hBridge32
theorem q11EdgeS004G003082P03LogH1_exact : hsum (q11EdgeS004G003082P03LogY ^ 2) 1 5 = q11EdgeS004G003082P03LogH1 := by
  have hBridge1 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt2 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge6 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge8 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P03LogH1 = N3.frac (2496946717592620880011196724009516377825397741575238350503937313032243243760025639023101806237) (7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P03LogH2 = N3.frac (33309011711346711557090837157856393319330595194745968078807242410945824) (163585294642521425798765570866691833494747825345661824179840656792420995) := rfl
  have hInt19 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (163585294642521425798765570866691833494747825345661824179840656792420995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5602457641914209895025 : Int) * (33309011711346711557090837157856393319330595194745968078807242410945824 : Int) * (7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351 : Int) = (37322465441368859732652668228021248493011661748874553330663041264042212743512338734000425120 : Int) * 225535943575448195662449 * 163585294642521425798765570866691833494747825345661824179840656792420995 := rfl
  have hBridge23 : ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH2) = N3.frac (37322465441368859732652668228021248493011661748874553330663041264042212743512338734000425120) (7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351 + (37322465441368859732652668228021248493011661748874553330663041264042212743512338734000425120 : Int) * 3) * (7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351 : Int) = (2496946717592620880011196724009516377825397741575238350503937313032243243760025639023101806237 : Int) * 3 * 7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH2)) = N3.frac (2496946717592620880011196724009516377825397741575238350503937313032243243760025639023101806237) (7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2496946717592620880011196724009516377825397741575238350503937313032243243760025639023101806237 : Int) * 7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351 = (2496946717592620880011196724009516377825397741575238350503937313032243243760025639023101806237 : Int) * 7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH2)) = q11EdgeS004G003082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P03LogY ^ 2) 1 4 q11EdgeS004G003082P03LogH2 q11EdgeS004G003082P03LogH1 q11EdgeS004G003082P03LogH2_exact hBridge32
theorem q11EdgeS004G003082P03LogH0_exact : hsum (q11EdgeS004G003082P03LogY ^ 2) 0 6 = q11EdgeS004G003082P03LogH0 := by
  have hBridge1 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt2 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge6 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge8 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G003082P03LogH0 = N3.frac (1678190067869395604167653315188792231424029624619188193180837192447979508566582425392746756776234727142745779563997524) (1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G003082P03LogH1 = N3.frac (2496946717592620880011196724009516377825397741575238350503937313032243243760025639023101806237) (7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351) := rfl
  have hInt19 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5602457641914209895025 : Int) * (2496946717592620880011196724009516377825397741575238350503937313032243243760025639023101806237 : Int) * (1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599 : Int) = (13989038219429381371008241507410942465543906406025112580281390530536058727170368872019003015616000552746815660270925 : Int) * 225535943575448195662449 * 7378872756453756060835632167344485387997158239479091391519822815304603093049539900867304143351 := rfl
  have hBridge23 : ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH1) = N3.frac (13989038219429381371008241507410942465543906406025112580281390530536058727170368872019003015616000552746815660270925) (1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599 + (13989038219429381371008241507410942465543906406025112580281390530536058727170368872019003015616000552746815660270925 : Int) * 1) * (1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599 : Int) = (1678190067869395604167653315188792231424029624619188193180837192447979508566582425392746756776234727142745779563997524 : Int) * 1 * 1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH1)) = N3.frac (1678190067869395604167653315188792231424029624619188193180837192447979508566582425392746756776234727142745779563997524) (1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1678190067869395604167653315188792231424029624619188193180837192447979508566582425392746756776234727142745779563997524 : Int) * 1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599 = (1678190067869395604167653315188792231424029624619188193180837192447979508566582425392746756776234727142745779563997524 : Int) * 1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G003082P03LogY ^ 2) * q11EdgeS004G003082P03LogH1)) = q11EdgeS004G003082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G003082P03LogY ^ 2) 0 5 q11EdgeS004G003082P03LogH1 q11EdgeS004G003082P03LogH0 q11EdgeS004G003082P03LogH1_exact hBridge32
theorem q11EdgeS004G003082P03LogP0_exact : (q11EdgeS004G003082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P03LogP0 := by
  have hBridge1 : q11EdgeS004G003082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G003082P03LogP1_exact : (q11EdgeS004G003082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P03LogP1 := by
  have hBridge1 : q11EdgeS004G003082P03LogP1 = N3.frac (5602457641914209895025) (225535943575448195662449) := rfl
  have hBridge2 : q11EdgeS004G003082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt4 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge8 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge10 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5602457641914209895025 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 1 * 225535943575448195662449 := rfl
  have hBridge15 : (q11EdgeS004G003082P03LogP0 * (q11EdgeS004G003082P03LogY ^ 2)) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5602457641914209895025 : Int) * 225535943575448195662449 = (5602457641914209895025 : Int) * 225535943575448195662449 := rfl
  have hBridge19 : (q11EdgeS004G003082P03LogP0 * (q11EdgeS004G003082P03LogY ^ 2)) = q11EdgeS004G003082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P03LogY ^ 2) 0 q11EdgeS004G003082P03LogP0 q11EdgeS004G003082P03LogP1 q11EdgeS004G003082P03LogP0_exact hBridge19
theorem q11EdgeS004G003082P03LogP2_exact : (q11EdgeS004G003082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P03LogP2 := by
  have hBridge1 : q11EdgeS004G003082P03LogP2 = N3.frac (31387531629442929305557018004211621519750625) (50866461844467752243898515699982188097948677601) := rfl
  have hBridge2 : q11EdgeS004G003082P03LogP1 = N3.frac (5602457641914209895025) (225535943575448195662449) := rfl
  have hBridge3 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt4 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge8 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge10 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge9.trans hBridge8
  have hInt11 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50866461844467752243898515699982188097948677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5602457641914209895025 : Int) * (5602457641914209895025 : Int) * (50866461844467752243898515699982188097948677601 : Int) = (31387531629442929305557018004211621519750625 : Int) * 225535943575448195662449 * 225535943575448195662449 := rfl
  have hBridge15 : (q11EdgeS004G003082P03LogP1 * (q11EdgeS004G003082P03LogY ^ 2)) = N3.frac (31387531629442929305557018004211621519750625) (50866461844467752243898515699982188097948677601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50866461844467752243898515699982188097948677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50866461844467752243898515699982188097948677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31387531629442929305557018004211621519750625 : Int) * 50866461844467752243898515699982188097948677601 = (31387531629442929305557018004211621519750625 : Int) * 50866461844467752243898515699982188097948677601 := rfl
  have hBridge19 : (q11EdgeS004G003082P03LogP1 * (q11EdgeS004G003082P03LogY ^ 2)) = q11EdgeS004G003082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P03LogY ^ 2) 1 q11EdgeS004G003082P03LogP1 q11EdgeS004G003082P03LogP2 q11EdgeS004G003082P03LogP1_exact hBridge19
theorem q11EdgeS004G003082P03LogP3_exact : (q11EdgeS004G003082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P03LogP3 := by
  have hBridge1 : q11EdgeS004G003082P03LogP3 = N3.frac (175847316438196511857387626878531746743109262963231874845428140625) (11472215468436567523549793281560206504826470868397062994430383723104849) := rfl
  have hBridge2 : q11EdgeS004G003082P03LogP2 = N3.frac (31387531629442929305557018004211621519750625) (50866461844467752243898515699982188097948677601) := rfl
  have hBridge3 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt4 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge8 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge10 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge9.trans hBridge8
  have hInt11 : (50866461844467752243898515699982188097948677601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11472215468436567523549793281560206504826470868397062994430383723104849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31387531629442929305557018004211621519750625 : Int) * (5602457641914209895025 : Int) * (11472215468436567523549793281560206504826470868397062994430383723104849 : Int) = (175847316438196511857387626878531746743109262963231874845428140625 : Int) * 50866461844467752243898515699982188097948677601 * 225535943575448195662449 := rfl
  have hBridge15 : (q11EdgeS004G003082P03LogP2 * (q11EdgeS004G003082P03LogY ^ 2)) = N3.frac (175847316438196511857387626878531746743109262963231874845428140625) (11472215468436567523549793281560206504826470868397062994430383723104849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11472215468436567523549793281560206504826470868397062994430383723104849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11472215468436567523549793281560206504826470868397062994430383723104849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175847316438196511857387626878531746743109262963231874845428140625 : Int) * 11472215468436567523549793281560206504826470868397062994430383723104849 = (175847316438196511857387626878531746743109262963231874845428140625 : Int) * 11472215468436567523549793281560206504826470868397062994430383723104849 := rfl
  have hBridge19 : (q11EdgeS004G003082P03LogP2 * (q11EdgeS004G003082P03LogY ^ 2)) = q11EdgeS004G003082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P03LogY ^ 2) 2 q11EdgeS004G003082P03LogP2 q11EdgeS004G003082P03LogP3 q11EdgeS004G003082P03LogP2_exact hBridge19
theorem q11EdgeS004G003082P03LogP4_exact : (q11EdgeS004G003082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P03LogP4 := by
  have hBridge1 : q11EdgeS004G003082P03LogP4 = N3.frac (985177141789280308816360002509950673541365731002384524218245913098126564166962187890625) (2587396940574693683669637253484429941245756785271889189234223584587328357303085419784639115201) := rfl
  have hBridge2 : q11EdgeS004G003082P03LogP3 = N3.frac (175847316438196511857387626878531746743109262963231874845428140625) (11472215468436567523549793281560206504826470868397062994430383723104849) := rfl
  have hBridge3 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt4 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge8 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge10 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge9.trans hBridge8
  have hInt11 : (11472215468436567523549793281560206504826470868397062994430383723104849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2587396940574693683669637253484429941245756785271889189234223584587328357303085419784639115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175847316438196511857387626878531746743109262963231874845428140625 : Int) * (5602457641914209895025 : Int) * (2587396940574693683669637253484429941245756785271889189234223584587328357303085419784639115201 : Int) = (985177141789280308816360002509950673541365731002384524218245913098126564166962187890625 : Int) * 11472215468436567523549793281560206504826470868397062994430383723104849 * 225535943575448195662449 := rfl
  have hBridge15 : (q11EdgeS004G003082P03LogP3 * (q11EdgeS004G003082P03LogY ^ 2)) = N3.frac (985177141789280308816360002509950673541365731002384524218245913098126564166962187890625) (2587396940574693683669637253484429941245756785271889189234223584587328357303085419784639115201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2587396940574693683669637253484429941245756785271889189234223584587328357303085419784639115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2587396940574693683669637253484429941245756785271889189234223584587328357303085419784639115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (985177141789280308816360002509950673541365731002384524218245913098126564166962187890625 : Int) * 2587396940574693683669637253484429941245756785271889189234223584587328357303085419784639115201 = (985177141789280308816360002509950673541365731002384524218245913098126564166962187890625 : Int) * 2587396940574693683669637253484429941245756785271889189234223584587328357303085419784639115201 := rfl
  have hBridge19 : (q11EdgeS004G003082P03LogP3 * (q11EdgeS004G003082P03LogY ^ 2)) = q11EdgeS004G003082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P03LogY ^ 2) 3 q11EdgeS004G003082P03LogP3 q11EdgeS004G003082P03LogP4 q11EdgeS004G003082P03LogP3_exact hBridge19
theorem q11EdgeS004G003082P03LogP5_exact : (q11EdgeS004G003082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P03LogP5 := by
  have hBridge1 : q11EdgeS004G003082P03LogP5 = N3.frac (5519413206656552569395263253661956389412151711006039776861483711363868318605347668057152131880257607431640625) (583551010396741402798823597264899932491936550542277963327467618854168482411222409429346095474502670362726909420787249) := rfl
  have hBridge2 : q11EdgeS004G003082P03LogP4 = N3.frac (985177141789280308816360002509950673541365731002384524218245913098126564166962187890625) (2587396940574693683669637253484429941245756785271889189234223584587328357303085419784639115201) := rfl
  have hBridge3 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt4 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge8 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge10 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge9.trans hBridge8
  have hInt11 : (2587396940574693683669637253484429941245756785271889189234223584587328357303085419784639115201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (583551010396741402798823597264899932491936550542277963327467618854168482411222409429346095474502670362726909420787249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (985177141789280308816360002509950673541365731002384524218245913098126564166962187890625 : Int) * (5602457641914209895025 : Int) * (583551010396741402798823597264899932491936550542277963327467618854168482411222409429346095474502670362726909420787249 : Int) = (5519413206656552569395263253661956389412151711006039776861483711363868318605347668057152131880257607431640625 : Int) * 2587396940574693683669637253484429941245756785271889189234223584587328357303085419784639115201 * 225535943575448195662449 := rfl
  have hBridge15 : (q11EdgeS004G003082P03LogP4 * (q11EdgeS004G003082P03LogY ^ 2)) = N3.frac (5519413206656552569395263253661956389412151711006039776861483711363868318605347668057152131880257607431640625) (583551010396741402798823597264899932491936550542277963327467618854168482411222409429346095474502670362726909420787249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (583551010396741402798823597264899932491936550542277963327467618854168482411222409429346095474502670362726909420787249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (583551010396741402798823597264899932491936550542277963327467618854168482411222409429346095474502670362726909420787249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5519413206656552569395263253661956389412151711006039776861483711363868318605347668057152131880257607431640625 : Int) * 583551010396741402798823597264899932491936550542277963327467618854168482411222409429346095474502670362726909420787249 = (5519413206656552569395263253661956389412151711006039776861483711363868318605347668057152131880257607431640625 : Int) * 583551010396741402798823597264899932491936550542277963327467618854168482411222409429346095474502670362726909420787249 := rfl
  have hBridge19 : (q11EdgeS004G003082P03LogP4 * (q11EdgeS004G003082P03LogY ^ 2)) = q11EdgeS004G003082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P03LogY ^ 2) 4 q11EdgeS004G003082P03LogP4 q11EdgeS004G003082P03LogP5 q11EdgeS004G003082P03LogP4_exact hBridge19
theorem q11EdgeS004G003082P03LogP6_exact : (q11EdgeS004G003082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P03LogP6 := by
  have hBridge1 : q11EdgeS004G003082P03LogP6 = N3.frac (30922278698515217173383760920380186451733417949177622582205760178873054040620061961498441731970146525990478667857303460644775390625) (131611727754235252417179376708453359787376746015362257270610828375488397880390777965131903770710056791436887351592850788829403334956647312801) := rfl
  have hBridge2 : q11EdgeS004G003082P03LogP5 = N3.frac (5519413206656552569395263253661956389412151711006039776861483711363868318605347668057152131880257607431640625) (583551010396741402798823597264899932491936550542277963327467618854168482411222409429346095474502670362726909420787249) := rfl
  have hBridge3 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hInt4 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge8 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge10 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge9.trans hBridge8
  have hInt11 : (583551010396741402798823597264899932491936550542277963327467618854168482411222409429346095474502670362726909420787249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131611727754235252417179376708453359787376746015362257270610828375488397880390777965131903770710056791436887351592850788829403334956647312801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5519413206656552569395263253661956389412151711006039776861483711363868318605347668057152131880257607431640625 : Int) * (5602457641914209895025 : Int) * (131611727754235252417179376708453359787376746015362257270610828375488397880390777965131903770710056791436887351592850788829403334956647312801 : Int) = (30922278698515217173383760920380186451733417949177622582205760178873054040620061961498441731970146525990478667857303460644775390625 : Int) * 583551010396741402798823597264899932491936550542277963327467618854168482411222409429346095474502670362726909420787249 * 225535943575448195662449 := rfl
  have hBridge15 : (q11EdgeS004G003082P03LogP5 * (q11EdgeS004G003082P03LogY ^ 2)) = N3.frac (30922278698515217173383760920380186451733417949177622582205760178873054040620061961498441731970146525990478667857303460644775390625) (131611727754235252417179376708453359787376746015362257270610828375488397880390777965131903770710056791436887351592850788829403334956647312801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131611727754235252417179376708453359787376746015362257270610828375488397880390777965131903770710056791436887351592850788829403334956647312801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131611727754235252417179376708453359787376746015362257270610828375488397880390777965131903770710056791436887351592850788829403334956647312801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30922278698515217173383760920380186451733417949177622582205760178873054040620061961498441731970146525990478667857303460644775390625 : Int) * 131611727754235252417179376708453359787376746015362257270610828375488397880390777965131903770710056791436887351592850788829403334956647312801 = (30922278698515217173383760920380186451733417949177622582205760178873054040620061961498441731970146525990478667857303460644775390625 : Int) * 131611727754235252417179376708453359787376746015362257270610828375488397880390777965131903770710056791436887351592850788829403334956647312801 := rfl
  have hBridge19 : (q11EdgeS004G003082P03LogP5 * (q11EdgeS004G003082P03LogY ^ 2)) = q11EdgeS004G003082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P03LogY ^ 2) 5 q11EdgeS004G003082P03LogP5 q11EdgeS004G003082P03LogP6 q11EdgeS004G003082P03LogP5_exact hBridge19
def q11EdgeS004G003082P03LogPositive : QI := ⟨((587373621935 : Rat) / 549755813888), ((1174747244039 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082P03LogPositive_exact : logPos q11EdgeS004G003082P03LogArgument q11EdgeS004G003082P03LogK = q11EdgeS004G003082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G003082P03LogArgument q11EdgeS004G003082P03LogK q11EdgeS004G003082P03LogDown q11EdgeS004G003082P03LogUp q11EdgeS004G003082P03LogY q11EdgeS004G003082P03LogH0 q11EdgeS004G003082P03LogP6 q11EdgeS004G003082P03LogPositive
    q11EdgeS004G003082P03LogDown_exact q11EdgeS004G003082P03LogUp_exact q11EdgeS004G003082P03LogY_exact q11EdgeS004G003082P03LogH0_exact q11EdgeS004G003082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P03LogDown = N3.frac (200028340199) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G003082P03LogUp = N3.frac (800113360797) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082P03LogY = N3.frac (-74849566745) (474906247143) := rfl
  have hBridge7 : q11EdgeS004G003082P03LogH0 = N3.frac (1678190067869395604167653315188792231424029624619188193180837192447979508566582425392746756776234727142745779563997524) (1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599) := rfl
  have hBridge8 : q11EdgeS004G003082P03LogP6 = N3.frac (30922278698515217173383760920380186451733417949177622582205760178873054040620061961498441731970146525990478667857303460644775390625) (131611727754235252417179376708453359787376746015362257270610828375488397880390777965131903770710056791436887351592850788829403334956647312801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (200028340199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200028340198 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G003082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (474906247143 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474906247142 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-74849566745 : Int) * 1 < (0 : Int) * 474906247143 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74849566744 rfl
  have hBridge16 : q11EdgeS004G003082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G003082P03LogY) = N3.frac (74849566745) (474906247143) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-74849566745) (474906247143))
  have hInt18 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-74849566745 : Int) * (1678190067869395604167653315188792231424029624619188193180837192447979508566582425392746756776234727142745779563997524 : Int) * (790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657 : Int) = (-125611799495786406216956366985244026401910391784791221873205027291113452166846710525978381210205062239057813370042489671652739380 : Int) * 474906247143 * 1664201029649966222796645073681381288958485718213163080600555801917443449839412056520727753760618726589998963903726599 := rfl
  have hBridge22 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogH0) = N3.frac (-125611799495786406216956366985244026401910391784791221873205027291113452166846710525978381210205062239057813370042489671652739380) (790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-125611799495786406216956366985244026401910391784791221873205027291113452166846710525978381210205062239057813370042489671652739380 : Int) * (790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657 : Int) = (-251223598991572812433912733970488052803820783569582443746410054582226904333693421051956762420410124478115626740084979343305478760 : Int) * 1 * 790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogH0)) = N3.frac (-251223598991572812433912733970488052803820783569582443746410054582226904333693421051956762420410124478115626740084979343305478760) (790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (131611727754235252417179376708453359787376746015362257270610828375488397880390777965131903770710056791436887351592850788829403334956647312801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62503231707770079149395977214067449140472638874822768626031054691061650287113980153726970528726923835189692030682205131431739123856149959923758533577543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74849566745 : Int) * (30922278698515217173383760920380186451733417949177622582205760178873054040620061961498441731970146525990478667857303460644775390625 : Int) * (62503231707770079149395977214067449140472638874822768626031054691061650287113980153726970528726923835189692030682205131431739123856149959923758533577543 : Int) = (2314519163352006480217358050509119396594565187733951479327229295832021797295383268973213234630592882744554210284283921513250596336119384765625 : Int) * 474906247143 * 131611727754235252417179376708453359787376746015362257270610828375488397880390777965131903770710056791436887351592850788829403334956647312801 := rfl
  have hBridge32 : ((-q11EdgeS004G003082P03LogY) * q11EdgeS004G003082P03LogP6) = N3.frac (2314519163352006480217358050509119396594565187733951479327229295832021797295383268973213234630592882744554210284283921513250596336119384765625) (62503231707770079149395977214067449140472638874822768626031054691061650287113980153726970528726923835189692030682205131431739123856149959923758533577543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (474906247143 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-74849566745 : Int) * (-74849566745 : Int) * (225535943575448195662449 : Int) = (5602457641914209895025 : Int) * 474906247143 * 474906247143 := rfl
  have hBridge37 : (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) = N3.frac (5602457641914209895025) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G003082P03LogY ^ 2) = (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogY) := pow_two q11EdgeS004G003082P03LogY
  have hBridge39 : (q11EdgeS004G003082P03LogY ^ 2) = N3.frac (5602457641914209895025) (225535943575448195662449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 225535943575448195662449 - (5602457641914209895025 : Int) * 1) * (225535943575448195662449 : Int) = (219933485933533985767424 : Int) * 1 * 225535943575448195662449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G003082P03LogY ^ 2)) = N3.frac (219933485933533985767424) (225535943575448195662449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (62503231707770079149395977214067449140472638874822768626031054691061650287113980153726970528726923835189692030682205131431739123856149959923758533577543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (225535943575448195662449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (60950611302462538341512120777258007844880688161082926242237829087221834933222597331004157603014429802348843489675420724648619995133446649180655995322368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (219933485933533985767424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2314519163352006480217358050509119396594565187733951479327229295832021797295383268973213234630592882744554210284283921513250596336119384765625 : Int) * 225535943575448195662449 * (60950611302462538341512120777258007844880688161082926242237829087221834933222597331004157603014429802348843489675420724648619995133446649180655995322368 : Int) = (2314519163352006480217358050509119396594565187733951479327229295832021797295383268973213234630592882744554210284283921513250596336119384765625 : Int) * 62503231707770079149395977214067449140472638874822768626031054691061650287113980153726970528726923835189692030682205131431739123856149959923758533577543 * (219933485933533985767424 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G003082P03LogY) * q11EdgeS004G003082P03LogP6) / ((1 : Rat) - (q11EdgeS004G003082P03LogY ^ 2))) = N3.frac (2314519163352006480217358050509119396594565187733951479327229295832021797295383268973213234630592882744554210284283921513250596336119384765625) (60950611302462538341512120777258007844880688161082926242237829087221834933222597331004157603014429802348843489675420724648619995133446649180655995322368) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (60950611302462538341512120777258007844880688161082926242237829087221834933222597331004157603014429802348843489675420724648619995133446649180655995322368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (30475305651231269170756060388629003922440344080541463121118914543610917466611298665502078801507214901174421744837710362324309997566723324590327997661184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2314519163352006480217358050509119396594565187733951479327229295832021797295383268973213234630592882744554210284283921513250596336119384765625 : Int) * (30475305651231269170756060388629003922440344080541463121118914543610917466611298665502078801507214901174421744837710362324309997566723324590327997661184 : Int) = (2314519163352006480217358050509119396594565187733951479327229295832021797295383268973213234630592882744554210284283921513250596336119384765625 : Int) * 1 * 60950611302462538341512120777258007844880688161082926242237829087221834933222597331004157603014429802348843489675420724648619995133446649180655995322368 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G003082P03LogY) * q11EdgeS004G003082P03LogP6) / ((1 : Rat) - (q11EdgeS004G003082P03LogY ^ 2)))) = N3.frac (2314519163352006480217358050509119396594565187733951479327229295832021797295383268973213234630592882744554210284283921513250596336119384765625) (30475305651231269170756060388629003922440344080541463121118914543610917466611298665502078801507214901174421744837710362324309997566723324590327997661184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G003082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G003082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G003082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G003082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((800113360797 : Int) * 274877906944 - (200028340199 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G003082P03LogUp - q11EdgeS004G003082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (800113360796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (200028340199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (800113360796 : Int) = (1 : Int) * 1099511627776 * (200028340199 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G003082P03LogUp - q11EdgeS004G003082P03LogDown) / q11EdgeS004G003082P03LogDown) = N3.frac (1) (800113360796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (30475305651231269170756060388629003922440344080541463121118914543610917466611298665502078801507214901174421744837710362324309997566723324590327997661184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-251223598991572812433912733970488052803820783569582443746410054582226904333693421051956762420410124478115626740084979343305478760 : Int) * 30475305651231269170756060388629003922440344080541463121118914543610917466611298665502078801507214901174421744837710362324309997566723324590327997661184 - (2314519163352006480217358050509119396594565187733951479327229295832021797295383268973213234630592882744554210284283921513250596336119384765625 : Int) * 790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657) * (2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168 : Int) = (-745908505490513611974407827106393300925782606683305458980165418583697872151914993785915039777849959214166394575711703484749570355955951948500244107795365 : Int) * 790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657 * 30475305651231269170756060388629003922440344080541463121118914543610917466611298665502078801507214901174421744837710362324309997566723324590327997661184 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P03LogY) * q11EdgeS004G003082P03LogP6) / ((1 : Rat) - (q11EdgeS004G003082P03LogY ^ 2))))) = N3.frac (-745908505490513611974407827106393300925782606683305458980165418583697872151914993785915039777849959214166394575711703484749570355955951948500244107795365) (2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G003082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1118945376942066062044246983492104197515443083859297113574102601937313387360129355069952043397929929442610966850520943593488631159132812496879222784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-745908505490513611974407827106393300925782606683305458980165418583697872151914993785915039777849959214166394575711703484749570355955951948500244107795365 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168) * (1118945376942066062044246983492104197515443083859297113574102601937313387360129355069952043397929929442610966850520943593488631159132812496879222784000000000000000000000 : Int) = (1195510774418320087312491446008688811855820025816280369478417402709117387712249950274718819190712487744125309923113166105278260355620830358245032762361160160762108798231 : Int) * 2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P03LogY) * q11EdgeS004G003082P03LogP6) / ((1 : Rat) - (q11EdgeS004G003082P03LogY ^ 2))))) + ((q11EdgeS004G003082P03LogK : Rat) * L2.lo)) = N3.frac (1195510774418320087312491446008688811855820025816280369478417402709117387712249950274718819190712487744125309923113166105278260355620830358245032762361160160762108798231) (1118945376942066062044246983492104197515443083859297113574102601937313387360129355069952043397929929442610966850520943593488631159132812496879222784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (30475305651231269170756060388629003922440344080541463121118914543610917466611298665502078801507214901174421744837710362324309997566723324590327997661184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-251223598991572812433912733970488052803820783569582443746410054582226904333693421051956762420410124478115626740084979343305478760 : Int) * 30475305651231269170756060388629003922440344080541463121118914543610917466611298665502078801507214901174421744837710362324309997566723324590327997661184 + (2314519163352006480217358050509119396594565187733951479327229295832021797295383268973213234630592882744554210284283921513250596336119384765625 : Int) * 790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657) * (2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168 : Int) = (-745908505134077660818198829152920161147378219607742420069136890767304560593783637002426016355975121081055090633050355100969846442915360112737858853889115 : Int) * 790339465482581929785065725992983507251734515560776282311450782528567952272162345775846619329659644630543993583777120283396856657 * 30475305651231269170756060388629003922440344080541463121118914543610917466611298665502078801507214901174421744837710362324309997566723324590327997661184 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P03LogY) * q11EdgeS004G003082P03LogP6) / ((1 : Rat) - (q11EdgeS004G003082P03LogY ^ 2))))) = N3.frac (-745908505134077660818198829152920161147378219607742420069136890767304560593783637002426016355975121081055090633050355100969846442915360112737858853889115) (2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (800113360796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-745908505134077660818198829152920161147378219607742420069136890767304560593783637002426016355975121081055090633050355100969846442915360112737858853889115 : Int) * 800113360796 + (1 : Int) * 2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168) * (2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168 : Int) = (-745908505131144828234563089100317905426947507453948288172899632998078835834539067287241667348283363181157735764395073555736181568361866055760661989385307 : Int) * 2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168 * 800113360796 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P03LogY) * q11EdgeS004G003082P03LogP6) / ((1 : Rat) - (q11EdgeS004G003082P03LogY ^ 2))))) + ((q11EdgeS004G003082P03LogUp - q11EdgeS004G003082P03LogDown) / q11EdgeS004G003082P03LogDown)) = N3.frac (-745908505131144828234563089100317905426947507453948288172899632998078835834539067287241667348283363181157735764395073555736181568361866055760661989385307) (2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G003082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1118945376942066062044246983492104197515443083859297113574102601937313387360129355069952043397929929442610966850520943593488631159132812496879222784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-745908505131144828234563089100317905426947507453948288172899632998078835834539067287241667348283363181157735764395073555736181568361866055760661989385307 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168) * (1118945376942066062044246983492104197515443083859297113574102601937313387360129355069952043397929929442610966850520943593488631159132812496879222784000000000000000000000 : Int) = (1195510774589680476900150297191800484710783105521140120899068647146345791584753345039804732715065866053134851886093789838700658797078146417613893893092424938893074275049 : Int) * 2346598535144807726148216649924433302027906494201692660326156419858040644929069997243660067716055547390430474352503697898971869812637695993455255819911168 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P03LogY) * q11EdgeS004G003082P03LogP6) / ((1 : Rat) - (q11EdgeS004G003082P03LogY ^ 2))))) + ((q11EdgeS004G003082P03LogUp - q11EdgeS004G003082P03LogDown) / q11EdgeS004G003082P03LogDown)) + ((q11EdgeS004G003082P03LogK : Rat) * L2.hi)) = N3.frac (1195510774589680476900150297191800484710783105521140120899068647146345791584753345039804732715065866053134851886093789838700658797078146417613893893092424938893074275049) (1118945376942066062044246983492104197515443083859297113574102601937313387360129355069952043397929929442610966850520943593488631159132812496879222784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1118945376942066062044246983492104197515443083859297113574102601937313387360129355069952043397929929442610966850520943593488631159132812496879222784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1174747243870 : Int) * 1118945376942066062044246983492104197515443083859297113574102601937313387360129355069952043397929929442610966850520943593488631159132812496879222784000000000000000000000 ≤ (1195510774418320087312491446008688811855820025816280369478417402709117387712249950274718819190712487744125309923113166105278260355620830358245032762361160160762108798231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 663103706412353132178659824907219478994205120186029918613146885995188526824373234288100104662871050597229909709067096663912958256393253438460659479388089445377959264256 rfl
  have hInt115 : (1195510774418320087312491446008688811855820025816280369478417402709117387712249950274718819190712487744125309923113166105278260355620830358245032762361160160762108798231 : Int) * 1099511627776 < ((1174747243870 : Int)+1) * 1118945376942066062044246983492104197515443083859297113574102601937313387360129355069952043397929929442610966850520943593488631159132812496879222784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455841670529712929865587158584884718521237963673267194960955715942124860535756120781851938735058878845381057141453846929575672902739559058418563304611910554622040735743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P03LogY) * q11EdgeS004G003082P03LogP6) / ((1 : Rat) - (q11EdgeS004G003082P03LogY ^ 2))))) + ((q11EdgeS004G003082P03LogK : Rat) * L2.lo))) = N3.frac (1174747243870) 1099511627776 := root129_rdn_cert (1174747243870 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1118945376942066062044246983492104197515443083859297113574102601937313387360129355069952043397929929442610966850520943593488631159132812496879222784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1174747244039 : Int)-1) * 1118945376942066062044246983492104197515443083859297113574102601937313387360129355069952043397929929442610966850520943593488631159132812496879222784000000000000000000000 < (1195510774589680476900150297191800484710783105521140120899068647146345791584753345039804732715065866053134851886093789838700658797078146417613893893092424938893074275049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1093021272001559614062425459780563223072141974131093111340977156285088996568171494185912816194454714271591412704588178702601945582843111020380105185421427771997132161023 rfl
  have hInt119 : (1195510774589680476900150297191800484710783105521140120899068647146345791584753345039804732715065866053134851886093789838700658797078146417613893893092424938893074275049 : Int) * 1099511627776 ≤ (1174747244039 : Int) * 1118945376942066062044246983492104197515443083859297113574102601937313387360129355069952043397929929442610966850520943593488631159132812496879222784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25924104940506447981821523711540974443301109728204002233125445652224390791957860884039227203475215171019554145932764890886685576289701476499117598578572228002867838976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P03LogY) * q11EdgeS004G003082P03LogP6) / ((1 : Rat) - (q11EdgeS004G003082P03LogY ^ 2))))) + ((q11EdgeS004G003082P03LogUp - q11EdgeS004G003082P03LogDown) / q11EdgeS004G003082P03LogDown)) + ((q11EdgeS004G003082P03LogK : Rat) * L2.hi))) = N3.frac (1174747244039) 1099511627776 := root129_rup_cert (1174747244039 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G003082P03LogPositive.lo = N3.frac (587373621935) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G003082P03LogPositive.hi = N3.frac (1174747244039) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1174747243870 : Int) * 549755813888 = (587373621935 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G003082P03LogY) * q11EdgeS004G003082P03LogP6) / ((1 : Rat) - (q11EdgeS004G003082P03LogY ^ 2))))) + ((q11EdgeS004G003082P03LogK : Rat) * L2.lo))) = q11EdgeS004G003082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1174747244039 : Int) * 1099511627776 = (1174747244039 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G003082P03LogY * q11EdgeS004G003082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G003082P03LogY) * q11EdgeS004G003082P03LogP6) / ((1 : Rat) - (q11EdgeS004G003082P03LogY ^ 2))))) + ((q11EdgeS004G003082P03LogUp - q11EdgeS004G003082P03LogDown) / q11EdgeS004G003082P03LogDown)) + ((q11EdgeS004G003082P03LogK : Rat) * L2.hi))) = q11EdgeS004G003082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G003082P03LogValue : QI := ⟨((587373621935 : Rat) / 549755813888), ((1174747244039 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G003082P03LogValue_exact : logI q11EdgeS004G003082P03LogArgument = q11EdgeS004G003082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G003082P03LogArgument q11EdgeS004G003082P03LogK q11EdgeS004G003082P03LogPositive q11EdgeS004G003082P03LogValue q11EdgeS004G003082P03LogK_exact q11EdgeS004G003082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P03LogArgument = N3.frac (8405838611041759094324416521530983653441) (2887814948136624278281903018221376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2887814948136624278281903018221376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2887814948136624278281903018221376562499 rfl
  have hInt7 : (0 : Int) * 2887814948136624278281903018221376562500 < (8405838611041759094324416521530983653441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8405838611041759094324416521530983653440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G003082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P03LogPositive.lo = N3.frac (587373621935) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G003082P03LogPositive.hi = N3.frac (1174747244039) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G003082P03LogValue.lo = N3.frac (587373621935) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G003082P03LogValue.hi = N3.frac (1174747244039) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (587373621935 : Int) * 549755813888 = (587373621935 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G003082P03LogPositive.lo = q11EdgeS004G003082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1174747244039 : Int) * 1099511627776 = (1174747244039 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G003082P03LogPositive.hi = q11EdgeS004G003082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G003082P03AtanMagnitude : Rat := ((28723999090326496757 : Rat) / 10436184367500000000)
def q11EdgeS004G003082P03AtanReduced : Rat := ((10436184367500000000 : Rat) / 28723999090326496757)
def q11EdgeS004G003082P03AtanRatio : Rat := ((13020738379673503243 : Rat) / 125332180728805987028)
def q11EdgeS004G003082P03AtanDown : Rat := ((57114035547 : Rat) / 549755813888)
def q11EdgeS004G003082P03AtanUp : Rat := ((114228071095 : Rat) / 1099511627776)
def q11EdgeS004G003082P03AtanIndex : Nat := 1
theorem q11EdgeS004G003082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G003082P03AtanArgument = q11EdgeS004G003082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G003082P03AtanArgument = N3.frac (28723999090326496757) (10436184367500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10436184367500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10436184367499999999 rfl
  have hInt5 : (0 : Int) * 10436184367500000000 ≤ (28723999090326496757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28723999090326496757 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G003082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G003082P03AtanMagnitude = N3.frac (28723999090326496757) (10436184367500000000) := rfl
  have hInt8 : (10436184367500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10436184367500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (28723999090326496757 : Int) * 10436184367500000000 = (28723999090326496757 : Int) * 10436184367500000000 := rfl
  have hBridge11 : q11EdgeS004G003082P03AtanArgument = q11EdgeS004G003082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G003082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G003082P03AtanMagnitude = q11EdgeS004G003082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G003082P03AtanMagnitude = N3.frac (28723999090326496757) (10436184367500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10436184367500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10436184367499999999 rfl
  have hInt5 : (1 : Int) * 10436184367500000000 < (28723999090326496757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18287814722826496756 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G003082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10436184367500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28723999090326496757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (28723999090326496757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10436184367500000000 * (28723999090326496757 : Int) = (10436184367500000000 : Int) * 1 * (28723999090326496757 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G003082P03AtanMagnitude) = N3.frac (10436184367500000000) (28723999090326496757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G003082P03AtanReduced = N3.frac (10436184367500000000) (28723999090326496757) := rfl
  have hInt14 : (28723999090326496757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (28723999090326496757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10436184367500000000 : Int) * 28723999090326496757 = (10436184367500000000 : Int) * 28723999090326496757 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G003082P03AtanMagnitude) = q11EdgeS004G003082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G003082P03AtanIndex_exact : atIdx q11EdgeS004G003082P03AtanReduced = q11EdgeS004G003082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G003082P03AtanReduced = N3.frac (10436184367500000000) (28723999090326496757) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (28723999090326496757 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28723999090326496756 rfl
  have hInt12 : (1 : Int) * 28723999090326496757 ≤ (10436184367500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54765475849673503243 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G003082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (28723999090326496757 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28723999090326496756 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (10436184367500000000 : Int) * 8 < (3 : Int) * 28723999090326496757 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682522330979490270 rfl
  have hBridge25 : q11EdgeS004G003082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G003082P03AtanIndex]
theorem q11EdgeS004G003082P03AtanRatio_exact : (q11EdgeS004G003082P03AtanReduced - (q11EdgeS004G003082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G003082P03AtanReduced * ((q11EdgeS004G003082P03AtanIndex : Rat) / 4)) = q11EdgeS004G003082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G003082P03AtanReduced = N3.frac (10436184367500000000) (28723999090326496757) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G003082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G003082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G003082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G003082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (28723999090326496757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (114895996361305987028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10436184367500000000 : Int) * 4 - (1 : Int) * 28723999090326496757) * (114895996361305987028 : Int) = (13020738379673503243 : Int) * 28723999090326496757 * 4 := rfl
  have hBridge16 : (q11EdgeS004G003082P03AtanReduced - ((q11EdgeS004G003082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (13020738379673503243) (114895996361305987028) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (28723999090326496757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28723999090326496757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10436184367500000000 : Int) * (1 : Int) * (28723999090326496757 : Int) = (2609046091875000000 : Int) * 28723999090326496757 * 4 := rfl
  have hBridge22 : (q11EdgeS004G003082P03AtanReduced * ((q11EdgeS004G003082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2609046091875000000) (28723999090326496757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28723999090326496757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28723999090326496757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 28723999090326496757 + (2609046091875000000 : Int) * 1) * (28723999090326496757 : Int) = (31333045182201496757 : Int) * 1 * 28723999090326496757 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G003082P03AtanReduced * ((q11EdgeS004G003082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (31333045182201496757) (28723999090326496757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (114895996361305987028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (28723999090326496757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125332180728805987028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31333045182201496757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (13020738379673503243 : Int) * 28723999090326496757 * (125332180728805987028 : Int) = (13020738379673503243 : Int) * 114895996361305987028 * (31333045182201496757 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P03AtanReduced - ((q11EdgeS004G003082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P03AtanReduced * ((q11EdgeS004G003082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (13020738379673503243) (125332180728805987028) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G003082P03AtanRatio = N3.frac (13020738379673503243) (125332180728805987028) := rfl
  have hInt35 : (125332180728805987028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (125332180728805987028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (13020738379673503243 : Int) * 125332180728805987028 = (13020738379673503243 : Int) * 125332180728805987028 := rfl
  have hBridge38 : ((q11EdgeS004G003082P03AtanReduced - ((q11EdgeS004G003082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G003082P03AtanReduced * ((q11EdgeS004G003082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G003082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G003082P03AtanDown_exact : rdn q11EdgeS004G003082P03AtanRatio = q11EdgeS004G003082P03AtanDown := by
  have hBridge1 : q11EdgeS004G003082P03AtanRatio = N3.frac (13020738379673503243) (125332180728805987028) := rfl
  have hInt2 : 0 < (125332180728805987028 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114228071094 : Int) * 125332180728805987028 ≤ (13020738379673503243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24143242160119108936 rfl
  have hInt4 : (13020738379673503243 : Int) * 1099511627776 < ((114228071094 : Int)+1) * 125332180728805987028 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101188938568686878091 rfl
  have hBridge5 : (rdn q11EdgeS004G003082P03AtanRatio) = N3.frac (114228071094) 1099511627776 := root129_rdn_cert (114228071094 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114228071094 : Int) * 549755813888 = (57114035547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G003082P03AtanRatio) = q11EdgeS004G003082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G003082P03AtanUp_exact : rup q11EdgeS004G003082P03AtanRatio = q11EdgeS004G003082P03AtanUp := by
  have hBridge1 : q11EdgeS004G003082P03AtanRatio = N3.frac (13020738379673503243) (125332180728805987028) := rfl
  have hInt2 : 0 < (125332180728805987028 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114228071095 : Int)-1) * 125332180728805987028 < (13020738379673503243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24143242160119108935 rfl
  have hInt4 : (13020738379673503243 : Int) * 1099511627776 ≤ (114228071095 : Int) * 125332180728805987028 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101188938568686878092 rfl
  have hBridge5 : (rup q11EdgeS004G003082P03AtanRatio) = N3.frac (114228071095) 1099511627776 := root129_rup_cert (114228071095 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G003082P03AtanUp = N3.frac (114228071095) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114228071095 : Int) * 1099511627776 = (114228071095 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G003082P03AtanRatio) = q11EdgeS004G003082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G003082P03AtanH0 : Rat := ((967394997931602459447989508669453720876181149936021597288245118447793258568087059984993457261791902691937961395709923893 : Rat) / (385 * 2 ^ 390))
def q11EdgeS004G003082P03AtanH1 : Rat := ((3191680738996910473902178681486395455758930612831941059811501398656123933947440066051367601906249 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS004G003082P03AtanH2 : Rat := ((2109486165566145128889503089121300877248345809001940173254388657495868293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS004G003082P03AtanH3 : Rat := ((996422084402406517737904231629640492769090714775 : Rat) / (77 * 2 ^ 156))
def q11EdgeS004G003082P03AtanH4 : Rat := ((3295187886432054414139103 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G003082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G003082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G003082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G003082P03AtanP1 : Rat := ((3262013056463979589209 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G003082P03AtanP2 : Rat := ((10640729180541474091649826484610552389245681 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G003082P03AtanP3 : Rat := ((34710197517223550790519326918165207878497138071519920539757456329 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G003082P03AtanP4 : Rat := ((113225117493626830734757800225392656179877195159393835071477356812844817564024177153761 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G003082P03AtanP5 : Rat := ((369341811583878862151515753932924086971964667311667487271192506005781504562553837723245787276362271609365049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G003082P03AtanP6 : Rat := ((1204797811684671949477064631626760337385918294754789319648273598397106814682495955222076761663270438386193287445259022752342156241 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G003082P03AtanH6_exact : hsum (-q11EdgeS004G003082P03AtanDown ^ 2) 6 0 = q11EdgeS004G003082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57114035547 : Int) * (57114035547 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03AtanDown ^ 2) = (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) := pow_two q11EdgeS004G003082P03AtanDown
  have hBridge8 : (q11EdgeS004G003082P03AtanDown ^ 2) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P03AtanDown ^ 2)) = N3.frac (-3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G003082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G003082P03AtanH5_exact : hsum (-q11EdgeS004G003082P03AtanDown ^ 2) 5 1 = q11EdgeS004G003082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57114035547 : Int) * (57114035547 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03AtanDown ^ 2) = (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) := pow_two q11EdgeS004G003082P03AtanDown
  have hBridge8 : (q11EdgeS004G003082P03AtanDown ^ 2) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P03AtanDown ^ 2)) = N3.frac (-3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3262013056463979589209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH6)) = q11EdgeS004G003082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P03AtanDown ^ 2) 5 0 q11EdgeS004G003082P03AtanH6 q11EdgeS004G003082P03AtanH5 q11EdgeS004G003082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0a16873495f7c776 : q11EdgeS004G003082P03AtanH4 = N3.frac (3295187886432054414139103) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanH4_exact : hsum (-q11EdgeS004G003082P03AtanDown ^ 2) 4 2 = q11EdgeS004G003082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57114035547 : Int) * (57114035547 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03AtanDown ^ 2) = (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) := pow_two q11EdgeS004G003082P03AtanDown
  have hBridge8 : (q11EdgeS004G003082P03AtanDown ^ 2) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P03AtanDown ^ 2)) = N3.frac (-3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P03AtanH4 = N3.frac (3295187886432054414139103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0a16873495f7c776
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3262013056463979589209 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3262013056463979589209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH5) = N3.frac (-3262013056463979589209) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3262013056463979589209 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295187886432054414139103 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH5)) = N3.frac (3295187886432054414139103) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295187886432054414139103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295187886432054414139103 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH5)) = q11EdgeS004G003082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P03AtanDown ^ 2) 4 1 q11EdgeS004G003082P03AtanH5 q11EdgeS004G003082P03AtanH4 q11EdgeS004G003082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_faafacee2784ca9b : q11EdgeS004G003082P03AtanH3 = N3.frac (996422084402406517737904231629640492769090714775) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanH3_exact : hsum (-q11EdgeS004G003082P03AtanDown ^ 2) 3 3 = q11EdgeS004G003082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57114035547 : Int) * (57114035547 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03AtanDown ^ 2) = (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) := pow_two q11EdgeS004G003082P03AtanDown
  have hBridge8 : (q11EdgeS004G003082P03AtanDown ^ 2) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P03AtanDown ^ 2)) = N3.frac (-3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P03AtanH3 = N3.frac (996422084402406517737904231629640492769090714775) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_faafacee2784ca9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P03AtanH4 = N3.frac (3295187886432054414139103) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0a16873495f7c776
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3262013056463979589209 : Int) * (3295187886432054414139103 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-1194327323227034075304155837543440463480415503 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH4) = N3.frac (-1194327323227034075304155837543440463480415503) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-1194327323227034075304155837543440463480415503 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (996422084402406517737904231629640492769090714775 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH4)) = N3.frac (996422084402406517737904231629640492769090714775) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (996422084402406517737904231629640492769090714775 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (996422084402406517737904231629640492769090714775 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH4)) = q11EdgeS004G003082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P03AtanDown ^ 2) 3 2 q11EdgeS004G003082P03AtanH4 q11EdgeS004G003082P03AtanH3 q11EdgeS004G003082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e7bc7faa036824d9 : q11EdgeS004G003082P03AtanH2 = N3.frac (2109486165566145128889503089121300877248345809001940173254388657495868293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanH2_exact : hsum (-q11EdgeS004G003082P03AtanDown ^ 2) 2 4 = q11EdgeS004G003082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57114035547 : Int) * (57114035547 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03AtanDown ^ 2) = (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) := pow_two q11EdgeS004G003082P03AtanDown
  have hBridge8 : (q11EdgeS004G003082P03AtanDown ^ 2) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P03AtanDown ^ 2)) = N3.frac (-3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P03AtanH2 = N3.frac (2109486165566145128889503089121300877248345809001940173254388657495868293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e7bc7faa036824d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P03AtanH3 = N3.frac (996422084402406517737904231629640492769090714775) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_faafacee2784ca9b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3262013056463979589209 : Int) * (996422084402406517737904231629640492769090714775 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-3250341849069703528080343292004592421319150885307777147133760686862975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH3) = N3.frac (-3250341849069703528080343292004592421319150885307777147133760686862975) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-3250341849069703528080343292004592421319150885307777147133760686862975 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2109486165566145128889503089121300877248345809001940173254388657495868293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH3)) = N3.frac (2109486165566145128889503089121300877248345809001940173254388657495868293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2109486165566145128889503089121300877248345809001940173254388657495868293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2109486165566145128889503089121300877248345809001940173254388657495868293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH3)) = q11EdgeS004G003082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P03AtanDown ^ 2) 2 3 q11EdgeS004G003082P03AtanH3 q11EdgeS004G003082P03AtanH2 q11EdgeS004G003082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9a0ee6f3cafc5629 : q11EdgeS004G003082P03AtanH1 = N3.frac (3191680738996910473902178681486395455758930612831941059811501398656123933947440066051367601906249) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanH1_exact : hsum (-q11EdgeS004G003082P03AtanDown ^ 2) 1 5 = q11EdgeS004G003082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57114035547 : Int) * (57114035547 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03AtanDown ^ 2) = (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) := pow_two q11EdgeS004G003082P03AtanDown
  have hBridge8 : (q11EdgeS004G003082P03AtanDown ^ 2) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P03AtanDown ^ 2)) = N3.frac (-3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P03AtanH1 = N3.frac (3191680738996910473902178681486395455758930612831941059811501398656123933947440066051367601906249) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9a0ee6f3cafc5629
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P03AtanH2 = N3.frac (2109486165566145128889503089121300877248345809001940173254388657495868293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e7bc7faa036824d9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3262013056463979589209 : Int) * (2109486165566145128889503089121300877248345809001940173254388657495868293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-6881171414506901566569810435885843030930995081164589997222214785920400175783795377200908050237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH2) = N3.frac (-6881171414506901566569810435885843030930995081164589997222214785920400175783795377200908050237) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-6881171414506901566569810435885843030930995081164589997222214785920400175783795377200908050237 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3191680738996910473902178681486395455758930612831941059811501398656123933947440066051367601906249 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH2)) = N3.frac (3191680738996910473902178681486395455758930612831941059811501398656123933947440066051367601906249) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3191680738996910473902178681486395455758930612831941059811501398656123933947440066051367601906249 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3191680738996910473902178681486395455758930612831941059811501398656123933947440066051367601906249 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH2)) = q11EdgeS004G003082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P03AtanDown ^ 2) 1 4 q11EdgeS004G003082P03AtanH2 q11EdgeS004G003082P03AtanH1 q11EdgeS004G003082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ddffddb4e86ea099 : q11EdgeS004G003082P03AtanH0 = N3.frac (967394997931602459447989508669453720876181149936021597288245118447793258568087059984993457261791902691937961395709923893) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanH0_exact : hsum (-q11EdgeS004G003082P03AtanDown ^ 2) 0 6 = q11EdgeS004G003082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57114035547 : Int) * (57114035547 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G003082P03AtanDown ^ 2) = (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) := pow_two q11EdgeS004G003082P03AtanDown
  have hBridge8 : (q11EdgeS004G003082P03AtanDown ^ 2) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G003082P03AtanDown ^ 2)) = N3.frac (-3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G003082P03AtanH0 = N3.frac (967394997931602459447989508669453720876181149936021597288245118447793258568087059984993457261791902691937961395709923893) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ddffddb4e86ea099
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G003082P03AtanH1 = N3.frac (3191680738996910473902178681486395455758930612831941059811501398656123933947440066051367601906249) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9a0ee6f3cafc5629
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3262013056463979589209 : Int) * (3191680738996910473902178681486395455758930612831941059811501398656123933947440066051367601906249 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-3470434747557508342566039398084923280983625688247008610000831032821325881604209480254063258572418697537352285450022347 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH1) = N3.frac (-3470434747557508342566039398084923280983625688247008610000831032821325881604209480254063258572418697537352285450022347) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-3470434747557508342566039398084923280983625688247008610000831032821325881604209480254063258572418697537352285450022347 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (967394997931602459447989508669453720876181149936021597288245118447793258568087059984993457261791902691937961395709923893 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH1)) = N3.frac (967394997931602459447989508669453720876181149936021597288245118447793258568087059984993457261791902691937961395709923893) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (967394997931602459447989508669453720876181149936021597288245118447793258568087059984993457261791902691937961395709923893 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (967394997931602459447989508669453720876181149936021597288245118447793258568087059984993457261791902691937961395709923893 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G003082P03AtanDown ^ 2)) * q11EdgeS004G003082P03AtanH1)) = q11EdgeS004G003082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G003082P03AtanDown ^ 2) 0 5 q11EdgeS004G003082P03AtanH1 q11EdgeS004G003082P03AtanH0 q11EdgeS004G003082P03AtanH1_exact hBridge33
theorem q11EdgeS004G003082P03AtanP0_exact : (q11EdgeS004G003082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G003082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G003082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G003082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2065615142256e86 : q11EdgeS004G003082P03AtanP1 = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanP1_exact : (q11EdgeS004G003082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G003082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G003082P03AtanP1 = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2065615142256e86
  have hBridge2 : q11EdgeS004G003082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57114035547 : Int) * (57114035547 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P03AtanDown ^ 2) = (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) := pow_two q11EdgeS004G003082P03AtanDown
  have hBridge10 : (q11EdgeS004G003082P03AtanDown ^ 2) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3262013056463979589209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P03AtanP0 * (q11EdgeS004G003082P03AtanDown ^ 2)) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3262013056463979589209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3262013056463979589209 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P03AtanP0 * (q11EdgeS004G003082P03AtanDown ^ 2)) = q11EdgeS004G003082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P03AtanDown ^ 2) 0 q11EdgeS004G003082P03AtanP0 q11EdgeS004G003082P03AtanP1 q11EdgeS004G003082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5a20d9ea1da31774 : q11EdgeS004G003082P03AtanP2 = N3.frac (10640729180541474091649826484610552389245681) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanP2_exact : (q11EdgeS004G003082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G003082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G003082P03AtanP2 = N3.frac (10640729180541474091649826484610552389245681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5a20d9ea1da31774
  have hBridge2 : q11EdgeS004G003082P03AtanP1 = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2065615142256e86
  have hBridge3 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57114035547 : Int) * (57114035547 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P03AtanDown ^ 2) = (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) := pow_two q11EdgeS004G003082P03AtanDown
  have hBridge10 : (q11EdgeS004G003082P03AtanDown ^ 2) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3262013056463979589209 : Int) * (3262013056463979589209 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10640729180541474091649826484610552389245681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P03AtanP1 * (q11EdgeS004G003082P03AtanDown ^ 2)) = N3.frac (10640729180541474091649826484610552389245681) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10640729180541474091649826484610552389245681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10640729180541474091649826484610552389245681 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P03AtanP1 * (q11EdgeS004G003082P03AtanDown ^ 2)) = q11EdgeS004G003082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P03AtanDown ^ 2) 1 q11EdgeS004G003082P03AtanP1 q11EdgeS004G003082P03AtanP2 q11EdgeS004G003082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_217c56e0da031656 : q11EdgeS004G003082P03AtanP3 = N3.frac (34710197517223550790519326918165207878497138071519920539757456329) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanP3_exact : (q11EdgeS004G003082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G003082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G003082P03AtanP3 = N3.frac (34710197517223550790519326918165207878497138071519920539757456329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_217c56e0da031656
  have hBridge2 : q11EdgeS004G003082P03AtanP2 = N3.frac (10640729180541474091649826484610552389245681) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5a20d9ea1da31774
  have hBridge3 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57114035547 : Int) * (57114035547 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P03AtanDown ^ 2) = (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) := pow_two q11EdgeS004G003082P03AtanDown
  have hBridge10 : (q11EdgeS004G003082P03AtanDown ^ 2) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10640729180541474091649826484610552389245681 : Int) * (3262013056463979589209 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (34710197517223550790519326918165207878497138071519920539757456329 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P03AtanP2 * (q11EdgeS004G003082P03AtanDown ^ 2)) = N3.frac (34710197517223550790519326918165207878497138071519920539757456329) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34710197517223550790519326918165207878497138071519920539757456329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (34710197517223550790519326918165207878497138071519920539757456329 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P03AtanP2 * (q11EdgeS004G003082P03AtanDown ^ 2)) = q11EdgeS004G003082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P03AtanDown ^ 2) 2 q11EdgeS004G003082P03AtanP2 q11EdgeS004G003082P03AtanP3 q11EdgeS004G003082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2f5badcc08dd763b : q11EdgeS004G003082P03AtanP4 = N3.frac (113225117493626830734757800225392656179877195159393835071477356812844817564024177153761) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanP4_exact : (q11EdgeS004G003082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G003082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G003082P03AtanP4 = N3.frac (113225117493626830734757800225392656179877195159393835071477356812844817564024177153761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2f5badcc08dd763b
  have hBridge2 : q11EdgeS004G003082P03AtanP3 = N3.frac (34710197517223550790519326918165207878497138071519920539757456329) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_217c56e0da031656
  have hBridge3 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57114035547 : Int) * (57114035547 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P03AtanDown ^ 2) = (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) := pow_two q11EdgeS004G003082P03AtanDown
  have hBridge10 : (q11EdgeS004G003082P03AtanDown ^ 2) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34710197517223550790519326918165207878497138071519920539757456329 : Int) * (3262013056463979589209 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (113225117493626830734757800225392656179877195159393835071477356812844817564024177153761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P03AtanP3 * (q11EdgeS004G003082P03AtanDown ^ 2)) = N3.frac (113225117493626830734757800225392656179877195159393835071477356812844817564024177153761) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113225117493626830734757800225392656179877195159393835071477356812844817564024177153761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (113225117493626830734757800225392656179877195159393835071477356812844817564024177153761 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P03AtanP3 * (q11EdgeS004G003082P03AtanDown ^ 2)) = q11EdgeS004G003082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P03AtanDown ^ 2) 3 q11EdgeS004G003082P03AtanP3 q11EdgeS004G003082P03AtanP4 q11EdgeS004G003082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9dbd5af76cdb8165 : q11EdgeS004G003082P03AtanP5 = N3.frac (369341811583878862151515753932924086971964667311667487271192506005781504562553837723245787276362271609365049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanP5_exact : (q11EdgeS004G003082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G003082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G003082P03AtanP5 = N3.frac (369341811583878862151515753932924086971964667311667487271192506005781504562553837723245787276362271609365049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9dbd5af76cdb8165
  have hBridge2 : q11EdgeS004G003082P03AtanP4 = N3.frac (113225117493626830734757800225392656179877195159393835071477356812844817564024177153761) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2f5badcc08dd763b
  have hBridge3 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57114035547 : Int) * (57114035547 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P03AtanDown ^ 2) = (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) := pow_two q11EdgeS004G003082P03AtanDown
  have hBridge10 : (q11EdgeS004G003082P03AtanDown ^ 2) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113225117493626830734757800225392656179877195159393835071477356812844817564024177153761 : Int) * (3262013056463979589209 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (369341811583878862151515753932924086971964667311667487271192506005781504562553837723245787276362271609365049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P03AtanP4 * (q11EdgeS004G003082P03AtanDown ^ 2)) = N3.frac (369341811583878862151515753932924086971964667311667487271192506005781504562553837723245787276362271609365049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (369341811583878862151515753932924086971964667311667487271192506005781504562553837723245787276362271609365049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (369341811583878862151515753932924086971964667311667487271192506005781504562553837723245787276362271609365049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P03AtanP4 * (q11EdgeS004G003082P03AtanDown ^ 2)) = q11EdgeS004G003082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P03AtanDown ^ 2) 4 q11EdgeS004G003082P03AtanP4 q11EdgeS004G003082P03AtanP5 q11EdgeS004G003082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4d899ec53cd6db12 : q11EdgeS004G003082P03AtanP6 = N3.frac (1204797811684671949477064631626760337385918294754789319648273598397106814682495955222076761663270438386193287445259022752342156241) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanP6_exact : (q11EdgeS004G003082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G003082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G003082P03AtanP6 = N3.frac (1204797811684671949477064631626760337385918294754789319648273598397106814682495955222076761663270438386193287445259022752342156241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4d899ec53cd6db12
  have hBridge2 : q11EdgeS004G003082P03AtanP5 = N3.frac (369341811583878862151515753932924086971964667311667487271192506005781504562553837723245787276362271609365049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9dbd5af76cdb8165
  have hBridge3 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57114035547 : Int) * (57114035547 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3262013056463979589209 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G003082P03AtanDown ^ 2) = (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanDown) := pow_two q11EdgeS004G003082P03AtanDown
  have hBridge10 : (q11EdgeS004G003082P03AtanDown ^ 2) = N3.frac (3262013056463979589209) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (369341811583878862151515753932924086971964667311667487271192506005781504562553837723245787276362271609365049 : Int) * (3262013056463979589209 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1204797811684671949477064631626760337385918294754789319648273598397106814682495955222076761663270438386193287445259022752342156241 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G003082P03AtanP5 * (q11EdgeS004G003082P03AtanDown ^ 2)) = N3.frac (1204797811684671949477064631626760337385918294754789319648273598397106814682495955222076761663270438386193287445259022752342156241) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1204797811684671949477064631626760337385918294754789319648273598397106814682495955222076761663270438386193287445259022752342156241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1204797811684671949477064631626760337385918294754789319648273598397106814682495955222076761663270438386193287445259022752342156241 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G003082P03AtanP5 * (q11EdgeS004G003082P03AtanDown ^ 2)) = q11EdgeS004G003082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G003082P03AtanDown ^ 2) 5 q11EdgeS004G003082P03AtanP5 q11EdgeS004G003082P03AtanP6 q11EdgeS004G003082P03AtanP5_exact hBridge19
def q11EdgeS004G003082P03AtanSeries : QI := ⟨((217084941606990411774721087026640050289920304086681787537537552031934823531095765528978439452655151606278214142491836726341530344484648585743751002627358517 : Rat) / (5005 * 2 ^ 507)), ((217084941608950665610327479977100480792495784006590683124625049499790260840257346829309370942570518892111780571646688390170234495110632425583732350517919947 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS004G003082P03AtanShifted : QI := ⟨((69696532417624936360252997404890068360776806213929685099814687336677423079410748853036155876658628585160358526001369988208134476406781886691132569449136080480408003274533 : Rat) / (477313995361328125 * 2 ^ 507)), ((69696532417811880734318446439442222821472643198054837862117051360707106703929213214650873913364861485733555197778159285531646767482006191617305897310700093619309597038811 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G003082P03AtanPositive : QI := ⟨((244449693961046855837580542111249488020126651695770120876595274033615500096536032724593455889422239093241553661784735332662651402273474703118802121062440967354606957487909 : Rat) / (477313995361328125 * 2 ^ 507)), ((244449693961233800212645949641438861112378641904542620669955029014703627280097702243515373001507219317251686784494822378188079455925507977490845344493594604042819420428507 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS004G003082P03AtanValue : QI := ⟨((1343932183631 : Rat) / 1099511627776), ((1343932183633 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_901aa9e7e3e2a9d0 : q11EdgeS004G003082P03AtanSeries.lo = N3.frac (217084941606990411774721087026640050289920304086681787537537552031934823531095765528978439452655151606278214142491836726341530344484648585743751002627358517) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1971856876ad626e : q11EdgeS004G003082P03AtanSeries.hi = N3.frac (217084941608950665610327479977100480792495784006590683124625049499790260840257346829309370942570518892111780571646688390170234495110632425583732350517919947) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanSeries_exact : atser q11EdgeS004G003082P03AtanRatio = q11EdgeS004G003082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G003082P03AtanRatio q11EdgeS004G003082P03AtanDown q11EdgeS004G003082P03AtanUp q11EdgeS004G003082P03AtanH0 q11EdgeS004G003082P03AtanP6 q11EdgeS004G003082P03AtanSeries
    q11EdgeS004G003082P03AtanDown_exact q11EdgeS004G003082P03AtanUp_exact q11EdgeS004G003082P03AtanH0_exact q11EdgeS004G003082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P03AtanDown = N3.frac (57114035547) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G003082P03AtanUp = N3.frac (114228071095) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G003082P03AtanH0 = N3.frac (967394997931602459447989508669453720876181149936021597288245118447793258568087059984993457261791902691937961395709923893) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ddffddb4e86ea099
  have hBridge7 : q11EdgeS004G003082P03AtanP6 = N3.frac (1204797811684671949477064631626760337385918294754789319648273598397106814682495955222076761663270438386193287445259022752342156241) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4d899ec53cd6db12
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (57114035547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57114035547 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G003082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (57114035547 : Int) * (967394997931602459447989508669453720876181149936021597288245118447793258568087059984993457261791902691937961395709923893 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (55251832299855534343585098795830244487193626183057274283280550500276489633564686663773637604612408015264109717473290326525466624471 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanH0) = N3.frac (55251832299855534343585098795830244487193626183057274283280550500276489633564686663773637604612408015264109717473290326525466624471) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57114035547 : Int) * (1204797811684671949477064631626760337385918294754789319648273598397106814682495955222076761663270438386193287445259022752342156241 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (68810865043506165677466857431947250345909050543862660850887443836033960835732015505237412444798674662263316733161312642099751689055101898827 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanP6) = N3.frac (68810865043506165677466857431947250345909050543862660850887443836033960835732015505237412444798674662263316733161312642099751689055101898827) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68810865043506165677466857431947250345909050543862660850887443836033960835732015505237412444798674662263316733161312642099751689055101898827 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (68810865043506165677466857431947250345909050543862660850887443836033960835732015505237412444798674662263316733161312642099751689055101898827 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanP6) / (13 : Rat)) = N3.frac (68810865043506165677466857431947250345909050543862660850887443836033960835732015505237412444798674662263316733161312642099751689055101898827) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((55251832299855534343585098795830244487193626183057274283280550500276489633564686663773637604612408015264109717473290326525466624471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (68810865043506165677466857431947250345909050543862660850887443836033960835732015505237412444798674662263316733161312642099751689055101898827 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (217084941606990411774721087026640050289920304086681787537537552031934823531095765528978439452655151606278214142491836726341530344484648585743751002627358517 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanH0) - ((q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanP6) / (13 : Rat))) = N3.frac (217084941606990411774721087026640050289920304086681787537537552031934823531095765528978439452655151606278214142491836726341530344484648585743751002627358517) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((55251832299855534343585098795830244487193626183057274283280550500276489633564686663773637604612408015264109717473290326525466624471 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (68810865043506165677466857431947250345909050543862660850887443836033960835732015505237412444798674662263316733161312642099751689055101898827 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (217084941607043396140804586774211699770142903469448137506456326280790006862849511678821953104594184413860709121981779480226064555219065394544323431089455307 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanH0) + ((q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanP6) / (13 : Rat))) = N3.frac (217084941607043396140804586774211699770142903469448137506456326280790006862849511678821953104594184413860709121981779480226064555219065394544323431089455307) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((114228071095 : Int) * 549755813888 - (57114035547 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G003082P03AtanUp - q11EdgeS004G003082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((217084941607043396140804586774211699770142903469448137506456326280790006862849511678821953104594184413860709121981779480226064555219065394544323431089455307 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (217084941608950665610327479977100480792495784006590683124625049499790260840257346829309370942570518892111780571646688390170234495110632425583732350517919947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanH0) + ((q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P03AtanUp - q11EdgeS004G003082P03AtanDown)) = N3.frac (217084941608950665610327479977100480792495784006590683124625049499790260840257346829309370942570518892111780571646688390170234495110632425583732350517919947) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G003082P03AtanSeries.lo = N3.frac (217084941606990411774721087026640050289920304086681787537537552031934823531095765528978439452655151606278214142491836726341530344484648585743751002627358517) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_901aa9e7e3e2a9d0
  have hBridge52 : q11EdgeS004G003082P03AtanSeries.hi = N3.frac (217084941608950665610327479977100480792495784006590683124625049499790260840257346829309370942570518892111780571646688390170234495110632425583732350517919947) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1971856876ad626e
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (217084941606990411774721087026640050289920304086681787537537552031934823531095765528978439452655151606278214142491836726341530344484648585743751002627358517 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (217084941606990411774721087026640050289920304086681787537537552031934823531095765528978439452655151606278214142491836726341530344484648585743751002627358517 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanH0) - ((q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanP6) / (13 : Rat))) = q11EdgeS004G003082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (217084941608950665610327479977100480792495784006590683124625049499790260840257346829309370942570518892111780571646688390170234495110632425583732350517919947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (217084941608950665610327479977100480792495784006590683124625049499790260840257346829309370942570518892111780571646688390170234495110632425583732350517919947 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanH0) + ((q11EdgeS004G003082P03AtanDown * q11EdgeS004G003082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G003082P03AtanUp - q11EdgeS004G003082P03AtanDown)) = q11EdgeS004G003082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_94bced45c58052c3 : q11EdgeS004G003082P03AtanShifted.lo = N3.frac (69696532417624936360252997404890068360776806213929685099814687336677423079410748853036155876658628585160358526001369988208134476406781886691132569449136080480408003274533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad8a2f345159fed2 : q11EdgeS004G003082P03AtanShifted.hi = N3.frac (69696532417811880734318446439442222821472643198054837862117051360707106703929213214650873913364861485733555197778159285531646767482006191617305897310700093619309597038811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanShifted_exact : atanS q11EdgeS004G003082P03AtanReduced = q11EdgeS004G003082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G003082P03AtanReduced q11EdgeS004G003082P03AtanRatio q11EdgeS004G003082P03AtanIndex q11EdgeS004G003082P03AtanSeries q11EdgeS004G003082P03AtanShifted
    q11EdgeS004G003082P03AtanIndex_exact q11EdgeS004G003082P03AtanRatio_exact q11EdgeS004G003082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G003082P03AtanSeries.lo = N3.frac (217084941606990411774721087026640050289920304086681787537537552031934823531095765528978439452655151606278214142491836726341530344484648585743751002627358517) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_901aa9e7e3e2a9d0
  have hBridge9 : q11EdgeS004G003082P03AtanSeries.hi = N3.frac (217084941608950665610327479977100480792495784006590683124625049499790260840257346829309370942570518892111780571646688390170234495110632425583732350517919947) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1971856876ad626e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (217084941606990411774721087026640050289920304086681787537537552031934823531095765528978439452655151606278214142491836726341530344484648585743751002627358517 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (69696532417624936360252997404890068360776806213929685099814687336677423079410748853036155876658628585160358526001369988208134476406781886691132569449136080480408003274533 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G003082P03AtanSeries.lo) = N3.frac (69696532417624936360252997404890068360776806213929685099814687336677423079410748853036155876658628585160358526001369988208134476406781886691132569449136080480408003274533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (217084941608950665610327479977100480792495784006590683124625049499790260840257346829309370942570518892111780571646688390170234495110632425583732350517919947 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (69696532417811880734318446439442222821472643198054837862117051360707106703929213214650873913364861485733555197778159285531646767482006191617305897310700093619309597038811 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G003082P03AtanSeries.hi) = N3.frac (69696532417811880734318446439442222821472643198054837862117051360707106703929213214650873913364861485733555197778159285531646767482006191617305897310700093619309597038811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G003082P03AtanShifted.lo = N3.frac (69696532417624936360252997404890068360776806213929685099814687336677423079410748853036155876658628585160358526001369988208134476406781886691132569449136080480408003274533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94bced45c58052c3
  have hBridge21 : q11EdgeS004G003082P03AtanShifted.hi = N3.frac (69696532417811880734318446439442222821472643198054837862117051360707106703929213214650873913364861485733555197778159285531646767482006191617305897310700093619309597038811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad8a2f345159fed2
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (69696532417624936360252997404890068360776806213929685099814687336677423079410748853036155876658628585160358526001369988208134476406781886691132569449136080480408003274533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (69696532417624936360252997404890068360776806213929685099814687336677423079410748853036155876658628585160358526001369988208134476406781886691132569449136080480408003274533 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G003082P03AtanSeries.lo) = q11EdgeS004G003082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (69696532417811880734318446439442222821472643198054837862117051360707106703929213214650873913364861485733555197778159285531646767482006191617305897310700093619309597038811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (69696532417811880734318446439442222821472643198054837862117051360707106703929213214650873913364861485733555197778159285531646767482006191617305897310700093619309597038811 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G003082P03AtanSeries.hi) = q11EdgeS004G003082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G003082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7d8d2ab39f5cae14 : q11EdgeS004G003082P03AtanPositive.lo = N3.frac (244449693961046855837580542111249488020126651695770120876595274033615500096536032724593455889422239093241553661784735332662651402273474703118802121062440967354606957487909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e451063789bab21f : q11EdgeS004G003082P03AtanPositive.hi = N3.frac (244449693961233800212645949641438861112378641904542620669955029014703627280097702243515373001507219317251686784494822378188079455925507977490845344493594604042819420428507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G003082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G003082P03AtanPositive_exact : atanP q11EdgeS004G003082P03AtanMagnitude = q11EdgeS004G003082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G003082P03AtanMagnitude q11EdgeS004G003082P03AtanReduced q11EdgeS004G003082P03AtanShifted q11EdgeS004G003082P03AtanPositive
    q11EdgeS004G003082P03AtanReduced_exact q11EdgeS004G003082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P03AtanMagnitude = N3.frac (28723999090326496757) (10436184367500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10436184367500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10436184367499999999 rfl
  have hInt7 : (1 : Int) * 10436184367500000000 < (28723999090326496757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18287814722826496756 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G003082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G003082P03AtanShifted.lo = N3.frac (69696532417624936360252997404890068360776806213929685099814687336677423079410748853036155876658628585160358526001369988208134476406781886691132569449136080480408003274533) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_94bced45c58052c3
  have hBridge24 : q11EdgeS004G003082P03AtanShifted.hi = N3.frac (69696532417811880734318446439442222821472643198054837862117051360707106703929213214650873913364861485733555197778159285531646767482006191617305897310700093619309597038811) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ad8a2f345159fed2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (69696532417811880734318446439442222821472643198054837862117051360707106703929213214650873913364861485733555197778159285531646767482006191617305897310700093619309597038811 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (244449693961046855837580542111249488020126651695770120876595274033615500096536032724593455889422239093241553661784735332662651402273474703118802121062440967354606957487909 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P03AtanShifted.hi) = N3.frac (244449693961046855837580542111249488020126651695770120876595274033615500096536032724593455889422239093241553661784735332662651402273474703118802121062440967354606957487909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (69696532417624936360252997404890068360776806213929685099814687336677423079410748853036155876658628585160358526001369988208134476406781886691132569449136080480408003274533 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (244449693961233800212645949641438861112378641904542620669955029014703627280097702243515373001507219317251686784494822378188079455925507977490845344493594604042819420428507 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P03AtanShifted.lo) = N3.frac (244449693961233800212645949641438861112378641904542620669955029014703627280097702243515373001507219317251686784494822378188079455925507977490845344493594604042819420428507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G003082P03AtanPositive.lo = N3.frac (244449693961046855837580542111249488020126651695770120876595274033615500096536032724593455889422239093241553661784735332662651402273474703118802121062440967354606957487909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d8d2ab39f5cae14
  have hBridge46 : q11EdgeS004G003082P03AtanPositive.hi = N3.frac (244449693961233800212645949641438861112378641904542620669955029014703627280097702243515373001507219317251686784494822378188079455925507977490845344493594604042819420428507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e451063789bab21f
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (244449693961046855837580542111249488020126651695770120876595274033615500096536032724593455889422239093241553661784735332662651402273474703118802121062440967354606957487909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (244449693961046855837580542111249488020126651695770120876595274033615500096536032724593455889422239093241553661784735332662651402273474703118802121062440967354606957487909 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G003082P03AtanShifted.hi) = q11EdgeS004G003082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (244449693961233800212645949641438861112378641904542620669955029014703627280097702243515373001507219317251686784494822378188079455925507977490845344493594604042819420428507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (244449693961233800212645949641438861112378641904542620669955029014703627280097702243515373001507219317251686784494822378188079455925507977490845344493594604042819420428507 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G003082P03AtanShifted.lo) = q11EdgeS004G003082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G003082P03AtanValue_exact : atanI q11EdgeS004G003082P03AtanArgument = q11EdgeS004G003082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G003082P03AtanArgument q11EdgeS004G003082P03AtanMagnitude q11EdgeS004G003082P03AtanPositive q11EdgeS004G003082P03AtanValue
    q11EdgeS004G003082P03AtanMagnitude_exact q11EdgeS004G003082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P03AtanArgument = N3.frac (28723999090326496757) (10436184367500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10436184367500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10436184367499999999 rfl
  have hInt7 : (0 : Int) * 10436184367500000000 ≤ (28723999090326496757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28723999090326496757 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G003082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G003082P03AtanPositive.lo = N3.frac (244449693961046855837580542111249488020126651695770120876595274033615500096536032724593455889422239093241553661784735332662651402273474703118802121062440967354606957487909) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d8d2ab39f5cae14
  have hBridge10 : q11EdgeS004G003082P03AtanPositive.hi = N3.frac (244449693961233800212645949641438861112378641904542620669955029014703627280097702243515373001507219317251686784494822378188079455925507977490845344493594604042819420428507) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e451063789bab21f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1343932183631 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (244449693961046855837580542111249488020126651695770120876595274033615500096536032724593455889422239093241553661784735332662651402273474703118802121062440967354606957487909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36261138461260371298203182255225495451395380709152946852382003609806728855229308062673831805511967558301777458314942160854098896789060565744291188387972440225656428560384 rfl
  have hInt13 : (244449693961046855837580542111249488020126651695770120876595274033615500096536032724593455889422239093241553661784735332662651402273474703118802121062440967354606957487909 : Int) * 1099511627776 < ((1343932183631 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 163730560666183355013027462674243910760082810702535764956259027851633086220520156624713458381147582082081375057046851728319880217128864144117882646876027559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS004G003082P03AtanPositive.lo) = N3.frac (1343932183631) 1099511627776 := root129_rdn_cert (1343932183631 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1343932183633 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (244449693961233800212645949641438861112378641904542620669955029014703627280097702243515373001507219317251686784494822378188079455925507977490845344493594604042819420428507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41816953465549944974298007524716457262982511959072070268471787453572515809479759926392188961003005987340384903267164741802686779791604677699916297722571359772639003410431 rfl
  have hInt17 : (244449693961233800212645949641438861112378641904542620669955029014703627280097702243515373001507219317251686784494822378188079455925507977490845344493594604042819420428507 : Int) * 1099511627776 ≤ (1343932183633 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 158174745661893781336932637404752948948495679452616641540169244007867299266269704760995101225656543653042767612094629147371292334126320032162257537541428640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS004G003082P03AtanPositive.hi) = N3.frac (1343932183633) 1099511627776 := root129_rup_cert (1343932183633 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G003082P03AtanValue.lo = N3.frac (1343932183631) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G003082P03AtanValue.hi = N3.frac (1343932183633) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1343932183631 : Int) * 1099511627776 = (1343932183631 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G003082P03AtanPositive.lo) = q11EdgeS004G003082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1343932183633 : Int) * 1099511627776 = (1343932183633 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G003082P03AtanPositive.hi) = q11EdgeS004G003082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G003082P03 : EV := ⟨⟨((-9561984301 : Rat) / 274877906944), ((-19123968533 : Rat) / 549755813888)⟩, ⟨((587373621935 : Rat) / 1099511627776), ((1174747244039 : Rat) / 2199023255552)⟩, ⟨((1343932183631 : Rat) / 1099511627776), ((1343932183633 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G003082P03AtU_exact : edge q11EdgeS004G003082P03U q11EdgeS004G003082Y = q11EdgeS004G003082P03 := by
  refine q11Edge082_exact q11EdgeS004G003082P03U q11EdgeS004G003082Y q11EdgeS004G003082P03LogArgument q11EdgeS004G003082P03AtanArgument q11EdgeS004G003082P03LogValue q11EdgeS004G003082P03AtanValue q11EdgeS004G003082P03
    q11EdgeS004G003082P03LogArgument_exact q11EdgeS004G003082P03AtanArgument_exact q11EdgeS004G003082P03LogValue_exact q11EdgeS004G003082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G003082P03U = N3.frac (86171997270979490271) (53738393613287551250) := rfl
  have hBridge5 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := rfl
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
  have hInt17 : 0 < (53738393613287551250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53738393613287551249 rfl
  have hInt18 : (0 : Int) * 53738393613287551250 ≤ (86171997270979490271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86171997270979490271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G003082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (42990714890630041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42990714890630040 rfl
  have hInt22 : (0 : Int) * 42990714890630041 ≤ (25046842482000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25046842482000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G003082P03LogValue.lo = N3.frac (587373621935) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G003082P03LogValue.hi = N3.frac (1174747244039) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (587373621935 : Int) * (1099511627776 : Int) = (587373621935 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.lo) = N3.frac (587373621935) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1174747244039 : Int) * (2199023255552 : Int) = (1174747244039 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.hi) = N3.frac (1174747244039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G003082P03AtanValue.lo = N3.frac (1343932183631) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G003082P03AtanValue.hi = N3.frac (1343932183633) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((587373621935 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-512138005841 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.lo) - (1 : Rat)) = N3.frac (-512138005841) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (53738393613287551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (59085988635813197737644523520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (86171997270979490271 : Int) * (-512138005841 : Int) * (59085988635813197737644523520000 : Int) = (-44131954841695530248200600672911 : Int) * 53738393613287551250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.lo) - (1 : Rat))) = N3.frac (-44131954841695530248200600672911) (59085988635813197737644523520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25046842482000000 : Int) * (1343932183631 : Int) * (369287428973832485860278272 : Int) = (262978575858562154782359375 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G003082Y * q11EdgeS004G003082P03AtanValue.lo) = N3.frac (262978575858562154782359375) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (59085988635813197737644523520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (59085988635813197737644523520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-44131954841695530248200600672911 : Int) * 369287428973832485860278272 + (262978575858562154782359375 : Int) * 59085988635813197737644523520000) * (59085988635813197737644523520000 : Int) = (-2055382704325585483023100672911 : Int) * 59085988635813197737644523520000 * 369287428973832485860278272 := rfl
  have hBridge57 : ((q11EdgeS004G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P03AtanValue.lo)) = N3.frac (-2055382704325585483023100672911) (59085988635813197737644523520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1174747244039 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1024276011513 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1024276011513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (53738393613287551250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (86171997270979490271 : Int) * (-1024276011513 : Int) * (118171977271626395475289047040000 : Int) = (-88263909668827992957605667490023 : Int) * 53738393613287551250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.hi) - (1 : Rat))) = N3.frac (-88263909668827992957605667490023) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (42990714890630041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25046842482000000 : Int) * (1343932183633 : Int) * (369287428973832485860278272 : Int) = (262978575858953511696140625 : Int) * 42990714890630041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G003082Y * q11EdgeS004G003082P03AtanValue.hi) = N3.frac (262978575858953511696140625) (369287428973832485860278272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (369287428973832485860278272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (118171977271626395475289047040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-88263909668827992957605667490023 : Int) * 369287428973832485860278272 + (262978575858953511696140625 : Int) * 118171977271626395475289047040000) * (118171977271626395475289047040000 : Int) = (-4110765393962869214840667490023 : Int) * 118171977271626395475289047040000 * 369287428973832485860278272 := rfl
  have hBridge77 : ((q11EdgeS004G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P03AtanValue.hi)) = N3.frac (-4110765393962869214840667490023) (118171977271626395475289047040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (59085988635813197737644523520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-38247937204 : Int) * 59085988635813197737644523520000 ≤ (-2055382704325585483023100672911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43179401820897968184366479704064 rfl
  have hInt80 : (-2055382704325585483023100672911 : Int) * 1099511627776 < ((-38247937204 : Int)+1) * 59085988635813197737644523520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15906586814915229553278043815935 rfl
  have hBridge81 : (rdn ((q11EdgeS004G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P03AtanValue.lo))) = N3.frac (-38247937204) 1099511627776 := root129_rdn_cert (-38247937204 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (118171977271626395475289047040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-38247937066 : Int)-1) * 118171977271626395475289047040000 < (-4110765393962869214840667490023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46756485162047656382769662001151 rfl
  have hInt84 : (-4110765393962869214840667490023 : Int) * 1099511627776 ≤ (-38247937066 : Int) * 118171977271626395475289047040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71415492109578739092519385038848 rfl
  have hBridge85 : (rup ((q11EdgeS004G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P03AtanValue.hi))) = N3.frac (-38247937066) 1099511627776 := root129_rup_cert (-38247937066 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G003082P03.g.lo = N3.frac (-9561984301) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-38247937204 : Int) * 274877906944 = (-9561984301 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P03AtanValue.lo))) = q11EdgeS004G003082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G003082P03.g.hi = N3.frac (-19123968533) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-38247937066 : Int) * 549755813888 = (-19123968533 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G003082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G003082Y * q11EdgeS004G003082P03AtanValue.hi))) = q11EdgeS004G003082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G003082P03.l.lo = N3.frac (587373621935) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (587373621935 : Int) * 1099511627776 = (587373621935 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.lo) = q11EdgeS004G003082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G003082P03.l.hi = N3.frac (1174747244039) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1174747244039 : Int) * 2199023255552 = (1174747244039 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G003082P03LogValue.hi) = q11EdgeS004G003082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G003082P03.a.lo = N3.frac (1343932183631) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1343932183631 : Int) * 1099511627776 = (1343932183631 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G003082P03AtanValue.lo = q11EdgeS004G003082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G003082P03.a.hi = N3.frac (1343932183633) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1343932183633 : Int) * 1099511627776 = (1343932183633 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G003082P03AtanValue.hi = q11EdgeS004G003082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G003082P03_exact : edge (q11EdgeS004G003082X - pinnedEdge 3) q11EdgeS004G003082Y = q11EdgeS004G003082P03 := by
  rw [q11EdgeS004G003082P03U_exact]
  exact q11EdgeS004G003082P03AtU_exact

end Li2Lean.P0.Q11Data
end
