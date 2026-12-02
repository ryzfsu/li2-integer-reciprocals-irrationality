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
def q11EdgeS003G012082P08U : Rat := ((5693470726751200550471 : Rat) / 5063226162868732645000)
def q11EdgeS003G012082P08LogArgument : Rat := ((34073430519872448081710250290919933418321841 : Rat) / 25636259176358429956649613388488696025000000)
def q11EdgeS003G012082P08AtanArgument : Rat := ((5693470726751200550471 : Rat) / 1287564213350000000000)
theorem q11EdgeS003G012082P08U_exact : q11EdgeS003G012082X - pinnedEdge 8 = q11EdgeS003G012082P08U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12022503430337116356721 : Int) * 32 - (40 : Int) * 5063226162868732645000) * (5063226162868732645000 : Int) = (5693470726751200550471 : Int) * 5063226162868732645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G012082X - pinnedEdge 8) = N3.frac (5693470726751200550471) (5063226162868732645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G012082P08U = N3.frac (5693470726751200550471) (5063226162868732645000) := rfl
  have hInt9 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5693470726751200550471 : Int) * 5063226162868732645000 = (5693470726751200550471 : Int) * 5063226162868732645000 := rfl
  have hBridge12 : (q11EdgeS003G012082X - pinnedEdge 8) = q11EdgeS003G012082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G012082P08LogArgument_exact : q11EdgeS003G012082P08U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082P08LogArgument := by
  have hBridge1 : q11EdgeS003G012082P08U = N3.frac (5693470726751200550471) (5063226162868732645000) := rfl
  have hInt2 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5693470726751200550471 : Int) * (5693470726751200550471 : Int) * (25636259176358429956649613388488696025000000 : Int) = (32415608916372843763487750290919933418321841 : Int) * 5063226162868732645000 * 5063226162868732645000 := rfl
  have hBridge6 : (q11EdgeS003G012082P08U * q11EdgeS003G012082P08U) = N3.frac (32415608916372843763487750290919933418321841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08U ^ 2) = (q11EdgeS003G012082P08U * q11EdgeS003G012082P08U) := pow_two q11EdgeS003G012082P08U
  have hBridge8 : (q11EdgeS003G012082P08U ^ 2) = N3.frac (32415608916372843763487750290919933418321841) (25636259176358429956649613388488696025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((32415608916372843763487750290919933418321841 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 25636259176358429956649613388488696025000000) * (25636259176358429956649613388488696025000000 : Int) = (34073430519872448081710250290919933418321841 : Int) * 25636259176358429956649613388488696025000000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082P08U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (34073430519872448081710250290919933418321841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082P08LogArgument = N3.frac (34073430519872448081710250290919933418321841) (25636259176358429956649613388488696025000000) := rfl
  have hInt23 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34073430519872448081710250290919933418321841 : Int) * 25636259176358429956649613388488696025000000 = (34073430519872448081710250290919933418321841 : Int) * 25636259176358429956649613388488696025000000 := rfl
  have hBridge26 : ((q11EdgeS003G012082P08U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082P08AtanArgument_exact : q11EdgeS003G012082P08U / q11EdgeS003G012082Y = q11EdgeS003G012082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G012082P08U = N3.frac (5693470726751200550471) (5063226162868732645000) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5693470726751200550471 : Int) * 1012645232573746529 * (1287564213350000000000 : Int) = (5693470726751200550471 : Int) * 5063226162868732645000 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082P08U / q11EdgeS003G012082Y) = N3.frac (5693470726751200550471) (1287564213350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082P08AtanArgument = N3.frac (5693470726751200550471) (1287564213350000000000) := rfl
  have hInt10 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5693470726751200550471 : Int) * 1287564213350000000000 = (5693470726751200550471 : Int) * 1287564213350000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082P08U / q11EdgeS003G012082Y) = q11EdgeS003G012082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082P08LogK : Int := 0
def q11EdgeS003G012082P08LogDown : Rat := ((1461372846837 : Rat) / 1099511627776)
def q11EdgeS003G012082P08LogUp : Rat := ((730686423419 : Rat) / 549755813888)
def q11EdgeS003G012082P08LogY : Rat := ((361861219061 : Rat) / 2560884474613)
theorem q11EdgeS003G012082P08LogK_exact : logRed q11EdgeS003G012082P08LogArgument = q11EdgeS003G012082P08LogK := by
  have hBridge1 : q11EdgeS003G012082P08LogArgument = N3.frac (34073430519872448081710250290919933418321841) (25636259176358429956649613388488696025000000) := rfl
  have hInt2 : (25636259176358429956649613388488696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7332649374176283489347089496989212636880239 : Int) * 34073430519872448081710250290919933418321841 + (9745903926887673788832164000464611518516203 : Int) * 25636259176358429956649613388488696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082P08LogArgument.num = (34073430519872448081710250290919933418321841 : Int) ∧ q11EdgeS003G012082P08LogArgument.den = (25636259176358429956649613388488696025000000 : Nat) := N3.canonical hInt2 (-7332649374176283489347089496989212636880239) (9745903926887673788832164000464611518516203) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 34073430519872448081710250290919933418321841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (34073430519872448081710250290919933418321841 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 34073430519872448081710250290919933418321841 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25636259176358429956649613388488696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25636259176358429956649613388488696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25636259176358429956649613388488696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34073430519872448081710250290919933418321841 : Int) * 1 * (25636259176358429956649613388488696025000000 : Int) = (34073430519872448081710250290919933418321841 : Int) * 25636259176358429956649613388488696025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082P08LogArgument / pow2z (0 : Int)) = N3.frac (34073430519872448081710250290919933418321841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (34073430519872448081710250290919933418321841 : Int) * 3 ≤ (4 : Int) * 25636259176358429956649613388488696025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 324745145816375581467702681194983845034477 rfl
  have hBridge42 : (q11EdgeS003G012082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt45 : (2 : Int) * 25636259176358429956649613388488696025000000 ≤ (34073430519872448081710250290919933418321841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50947773206900484331831524095782408204965523 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G012082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G012082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 34073430519872448081710250290919933418321841 : Int) - (Nat.log2 25636259176358429956649613388488696025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G012082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G012082P08LogDown_exact : rdn (q11EdgeS003G012082P08LogArgument / pow2z q11EdgeS003G012082P08LogK) = q11EdgeS003G012082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G012082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P08LogArgument = N3.frac (34073430519872448081710250290919933418321841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34073430519872448081710250290919933418321841 : Int) * 1 * (25636259176358429956649613388488696025000000 : Int) = (34073430519872448081710250290919933418321841 : Int) * 25636259176358429956649613388488696025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P08LogArgument / pow2z q11EdgeS003G012082P08LogK) = N3.frac (34073430519872448081710250290919933418321841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25636259176358429956649613388488696025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1461372846837 : Int) * 25636259176358429956649613388488696025000000 ≤ (34073430519872448081710250290919933418321841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11309673762577935302597790216411617238055616 rfl
  have hInt18 : (34073430519872448081710250290919933418321841 : Int) * 1099511627776 < ((1461372846837 : Int)+1) * 25636259176358429956649613388488696025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14326585413780494654051823172077078786944383 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082P08LogArgument / pow2z q11EdgeS003G012082P08LogK)) = N3.frac (1461372846837) 1099511627776 := root129_rdn_cert (1461372846837 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P08LogDown = N3.frac (1461372846837) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1461372846837 : Int) * 1099511627776 = (1461372846837 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082P08LogArgument / pow2z q11EdgeS003G012082P08LogK)) = q11EdgeS003G012082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P08LogUp_exact : rup (q11EdgeS003G012082P08LogArgument / pow2z q11EdgeS003G012082P08LogK) = q11EdgeS003G012082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G012082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G012082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P08LogArgument = N3.frac (34073430519872448081710250290919933418321841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34073430519872448081710250290919933418321841 : Int) * 1 * (25636259176358429956649613388488696025000000 : Int) = (34073430519872448081710250290919933418321841 : Int) * 25636259176358429956649613388488696025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P08LogArgument / pow2z q11EdgeS003G012082P08LogK) = N3.frac (34073430519872448081710250290919933418321841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25636259176358429956649613388488696025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1461372846838 : Int)-1) * 25636259176358429956649613388488696025000000 < (34073430519872448081710250290919933418321841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11309673762577935302597790216411617238055615 rfl
  have hInt18 : (34073430519872448081710250290919933418321841 : Int) * 1099511627776 ≤ (1461372846838 : Int) * 25636259176358429956649613388488696025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14326585413780494654051823172077078786944384 rfl
  have hBridge19 : (rup (q11EdgeS003G012082P08LogArgument / pow2z q11EdgeS003G012082P08LogK)) = N3.frac (1461372846838) 1099511627776 := root129_rup_cert (1461372846838 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082P08LogUp = N3.frac (730686423419) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1461372846838 : Int) * 549755813888 = (730686423419 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082P08LogArgument / pow2z q11EdgeS003G012082P08LogK)) = q11EdgeS003G012082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082P08LogY_exact : logCoordinate q11EdgeS003G012082P08LogDown = q11EdgeS003G012082P08LogY := by
  have hBridge1 : q11EdgeS003G012082P08LogDown = N3.frac (1461372846837) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1461372846837 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (361861219061 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082P08LogDown - (1 : Rat)) = N3.frac (361861219061) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1461372846837 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2560884474613 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082P08LogDown + (1 : Rat)) = N3.frac (2560884474613) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (361861219061 : Int) * 1099511627776 * (2560884474613 : Int) = (361861219061 : Int) * 1099511627776 * (2560884474613 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082P08LogDown - (1 : Rat)) / (q11EdgeS003G012082P08LogDown + (1 : Rat))) = N3.frac (361861219061) (2560884474613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082P08LogDown = ((q11EdgeS003G012082P08LogDown - (1 : Rat)) / (q11EdgeS003G012082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082P08LogDown = N3.frac (361861219061) (2560884474613) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt23 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (361861219061 : Int) * 2560884474613 = (361861219061 : Int) * 2560884474613 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082P08LogDown = q11EdgeS003G012082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082P08LogH0 : Rat := ((42317391741842982638551954292630772401925063810245279885170632056657903135649856590460281823146045374853703156651073756174062732 : Rat) / 42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785)
def q11EdgeS003G012082P08LogH1 : Rat := ((2162460925859392760846124701623109904181671082369910035011348099510454718733715136732059030239295035907 : Rat) / 6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265)
def q11EdgeS003G012082P08LogH2 : Rat := ((198298589553216177934615093340237024843300749610985677085828572502974076284512 : Rat) / 977334348394756263177955969966952999319392135951860615619103749576337481555185)
def q11EdgeS003G012082P08LogH3 : Rat := ((4325100473127153082853547239470633811489412723247295 : Rat) / 29805278451591000546478118536176362840078397147979173)
def q11EdgeS003G012082P08LogH4 : Rat := ((73317914092195728723992948 : Rat) / 649254799939076203108477131)
def q11EdgeS003G012082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P08LogP1 : Rat := ((130943541860313029721721 : Rat) / 6558129292313901041499769)
def q11EdgeS003G012082P08LogP2 : Rat := ((17146211154923550700539293817088800726699201841 : Rat) / 43009059814705628494196419244121735699968827053361)
def q11EdgeS003G012082P08LogP3 : Rat := ((2245185618110498179962294569607625611041924519061396837987161040888361 : Rat) / 282058975005701663254821347753810389413965984401691375359048701176432173609)
def q11EdgeS003G012082P08LogP4 : Rat := ((293992556969224802362595652820169082022073225985860390982109535712434940532691556346457789281 : Rat) / 1849779226144926550823211005841926703301799939295580670035253355384090730837208649128002157941396321)
def q11EdgeS003G012082P08LogP5 : Rat := ((38496426690120151048212892442356491784576660767466287480591665124736275564022711527835209814825940875902704286672601 : Rat) / 12131091327294782675773755986151891773715330513008916443008238535471047923525843294777303446389946181125237964627683858949849)
def q11EdgeS003G012082P08LogP6 : Rat := ((5040858459770219772945248947700061487212055438240545395653480030088305215900531254029114353278425552171531436261550991676106338100065266321 : Rat) / 79557265381267035586932655274988001530038179374156885467623277665694116814877070563670305098868510297323210580583317150958731278964175702396316084881)
theorem q11EdgeS003G012082P08LogH6_exact : hsum (q11EdgeS003G012082P08LogY ^ 2) 6 0 = q11EdgeS003G012082P08LogH6 := by
  have hBridge1 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt2 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge6 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge8 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082P08LogH5_exact : hsum (q11EdgeS003G012082P08LogY ^ 2) 5 1 = q11EdgeS003G012082P08LogH5 := by
  have hBridge1 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt2 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge6 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge8 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130943541860313029721721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6558129292313901041499769 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH6)) = q11EdgeS003G012082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P08LogY ^ 2) 5 0 q11EdgeS003G012082P08LogH6 q11EdgeS003G012082P08LogH5 q11EdgeS003G012082P08LogH6_exact hBridge32
theorem q11EdgeS003G012082P08LogH4_exact : hsum (q11EdgeS003G012082P08LogY ^ 2) 4 2 = q11EdgeS003G012082P08LogH4 := by
  have hBridge1 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt2 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge6 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge8 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P08LogH4 = N3.frac (73317914092195728723992948) (649254799939076203108477131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72139422215452911456497459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130943541860313029721721 : Int) * (1 : Int) * (72139422215452911456497459 : Int) = (130943541860313029721721 : Int) * 6558129292313901041499769 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH5) = N3.frac (130943541860313029721721) (72139422215452911456497459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72139422215452911456497459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (649254799939076203108477131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72139422215452911456497459 + (130943541860313029721721 : Int) * 9) * (649254799939076203108477131 : Int) = (73317914092195728723992948 : Int) * 9 * 72139422215452911456497459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH5)) = N3.frac (73317914092195728723992948) (649254799939076203108477131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (649254799939076203108477131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (649254799939076203108477131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73317914092195728723992948 : Int) * 649254799939076203108477131 = (73317914092195728723992948 : Int) * 649254799939076203108477131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH5)) = q11EdgeS003G012082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P08LogY ^ 2) 4 1 q11EdgeS003G012082P08LogH5 q11EdgeS003G012082P08LogH4 q11EdgeS003G012082P08LogH5_exact hBridge32
theorem q11EdgeS003G012082P08LogH3_exact : hsum (q11EdgeS003G012082P08LogY ^ 2) 3 3 = q11EdgeS003G012082P08LogH3 := by
  have hBridge1 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt2 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge6 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge8 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P08LogH3 = N3.frac (4325100473127153082853547239470633811489412723247295) (29805278451591000546478118536176362840078397147979173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P08LogH4 = N3.frac (73317914092195728723992948) (649254799939076203108477131) := rfl
  have hInt19 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (649254799939076203108477131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4257896921655857220925445505168051834296913878282739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130943541860313029721721 : Int) * (73317914092195728723992948 : Int) * (4257896921655857220925445505168051834296913878282739 : Int) = (9600507353042265989728819186083139598928406423508 : Int) * 6558129292313901041499769 * 649254799939076203108477131 := rfl
  have hBridge23 : ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH4) = N3.frac (9600507353042265989728819186083139598928406423508) (4257896921655857220925445505168051834296913878282739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4257896921655857220925445505168051834296913878282739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29805278451591000546478118536176362840078397147979173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4257896921655857220925445505168051834296913878282739 + (9600507353042265989728819186083139598928406423508 : Int) * 7) * (29805278451591000546478118536176362840078397147979173 : Int) = (4325100473127153082853547239470633811489412723247295 : Int) * 7 * 4257896921655857220925445505168051834296913878282739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH4)) = N3.frac (4325100473127153082853547239470633811489412723247295) (29805278451591000546478118536176362840078397147979173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29805278451591000546478118536176362840078397147979173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29805278451591000546478118536176362840078397147979173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4325100473127153082853547239470633811489412723247295 : Int) * 29805278451591000546478118536176362840078397147979173 = (4325100473127153082853547239470633811489412723247295 : Int) * 29805278451591000546478118536176362840078397147979173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH4)) = q11EdgeS003G012082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P08LogY ^ 2) 3 2 q11EdgeS003G012082P08LogH4 q11EdgeS003G012082P08LogH3 q11EdgeS003G012082P08LogH4_exact hBridge32
theorem q11EdgeS003G012082P08LogH2_exact : hsum (q11EdgeS003G012082P08LogY ^ 2) 2 4 = q11EdgeS003G012082P08LogH2 := by
  have hBridge1 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt2 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge6 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge8 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P08LogH2 = N3.frac (198298589553216177934615093340237024843300749610985677085828572502974076284512) (977334348394756263177955969966952999319392135951860615619103749576337481555185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P08LogH3 = N3.frac (4325100473127153082853547239470633811489412723247295) (29805278451591000546478118536176362840078397147979173) := rfl
  have hInt19 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29805278451591000546478118536176362840078397147979173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (195466869678951252635591193993390599863878427190372123123820749915267496311037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130943541860313029721721 : Int) * (4325100473127153082853547239470633811489412723247295 : Int) * (195466869678951252635591193993390599863878427190372123123820749915267496311037 : Int) = (566343974852985059804779869369284995884464484122710792401564517541315994695 : Int) * 6558129292313901041499769 * 29805278451591000546478118536176362840078397147979173 := rfl
  have hBridge23 : ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH3) = N3.frac (566343974852985059804779869369284995884464484122710792401564517541315994695) (195466869678951252635591193993390599863878427190372123123820749915267496311037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195466869678951252635591193993390599863878427190372123123820749915267496311037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (977334348394756263177955969966952999319392135951860615619103749576337481555185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 195466869678951252635591193993390599863878427190372123123820749915267496311037 + (566343974852985059804779869369284995884464484122710792401564517541315994695 : Int) * 5) * (977334348394756263177955969966952999319392135951860615619103749576337481555185 : Int) = (198298589553216177934615093340237024843300749610985677085828572502974076284512 : Int) * 5 * 195466869678951252635591193993390599863878427190372123123820749915267496311037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH3)) = N3.frac (198298589553216177934615093340237024843300749610985677085828572502974076284512) (977334348394756263177955969966952999319392135951860615619103749576337481555185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (977334348394756263177955969966952999319392135951860615619103749576337481555185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (977334348394756263177955969966952999319392135951860615619103749576337481555185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198298589553216177934615093340237024843300749610985677085828572502974076284512 : Int) * 977334348394756263177955969966952999319392135951860615619103749576337481555185 = (198298589553216177934615093340237024843300749610985677085828572502974076284512 : Int) * 977334348394756263177955969966952999319392135951860615619103749576337481555185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH3)) = q11EdgeS003G012082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P08LogY ^ 2) 2 3 q11EdgeS003G012082P08LogH3 q11EdgeS003G012082P08LogH2 q11EdgeS003G012082P08LogH3_exact hBridge32
theorem q11EdgeS003G012082P08LogH1_exact : hsum (q11EdgeS003G012082P08LogY ^ 2) 1 5 = q11EdgeS003G012082P08LogH1 := by
  have hBridge1 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt2 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge6 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge8 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P08LogH1 = N3.frac (2162460925859392760846124701623109904181671082369910035011348099510454718733715136732059030239295035907) (6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P08LogH2 = N3.frac (198298589553216177934615093340237024843300749610985677085828572502974076284512) (977334348394756263177955969966952999319392135951860615619103749576337481555185) := rfl
  have hInt19 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (977334348394756263177955969966952999319392135951860615619103749576337481555185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130943541860313029721721 : Int) * (198298589553216177934615093340237024843300749610985677085828572502974076284512 : Int) * (6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265 : Int) = (25965919662002594645315989875684561868092152483514361120630474041829924616739146989216537816982285152 : Int) * 6558129292313901041499769 * 977334348394756263177955969966952999319392135951860615619103749576337481555185 := rfl
  have hBridge23 : ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH2) = N3.frac (25965919662002594645315989875684561868092152483514361120630474041829924616739146989216537816982285152) (6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265 + (25965919662002594645315989875684561868092152483514361120630474041829924616739146989216537816982285152 : Int) * 3) * (6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265 : Int) = (2162460925859392760846124701623109904181671082369910035011348099510454718733715136732059030239295035907 : Int) * 3 * 6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH2)) = N3.frac (2162460925859392760846124701623109904181671082369910035011348099510454718733715136732059030239295035907) (6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2162460925859392760846124701623109904181671082369910035011348099510454718733715136732059030239295035907 : Int) * 6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265 = (2162460925859392760846124701623109904181671082369910035011348099510454718733715136732059030239295035907 : Int) * 6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH2)) = q11EdgeS003G012082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P08LogY ^ 2) 1 4 q11EdgeS003G012082P08LogH2 q11EdgeS003G012082P08LogH1 q11EdgeS003G012082P08LogH2_exact hBridge32
theorem q11EdgeS003G012082P08LogH0_exact : hsum (q11EdgeS003G012082P08LogY ^ 2) 0 6 = q11EdgeS003G012082P08LogH0 := by
  have hBridge1 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt2 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge6 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge8 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082P08LogH0 = N3.frac (42317391741842982638551954292630772401925063810245279885170632056657903135649856590460281823146045374853703156651073756174062732) (42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082P08LogH1 = N3.frac (2162460925859392760846124701623109904181671082369910035011348099510454718733715136732059030239295035907) (6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265) := rfl
  have hInt19 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (130943541860313029721721 : Int) * (2162460925859392760846124701623109904181671082369910035011348099510454718733715136732059030239295035907 : Int) * (42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785 : Int) = (283160292766560666995889800614467406001443582669384410147085531250722080632809574056925381404881857254753609216149184912835947 : Int) * 6558129292313901041499769 * 6409485018592170498602426135242276026940736789659187021672152876405874382350927969228527477266938252265 := rfl
  have hBridge23 : ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH1) = N3.frac (283160292766560666995889800614467406001443582669384410147085531250722080632809574056925381404881857254753609216149184912835947) (42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785 + (283160292766560666995889800614467406001443582669384410147085531250722080632809574056925381404881857254753609216149184912835947 : Int) * 1) * (42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785 : Int) = (42317391741842982638551954292630772401925063810245279885170632056657903135649856590460281823146045374853703156651073756174062732 : Int) * 1 * 42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH1)) = N3.frac (42317391741842982638551954292630772401925063810245279885170632056657903135649856590460281823146045374853703156651073756174062732) (42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42317391741842982638551954292630772401925063810245279885170632056657903135649856590460281823146045374853703156651073756174062732 : Int) * 42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785 = (42317391741842982638551954292630772401925063810245279885170632056657903135649856590460281823146045374853703156651073756174062732 : Int) * 42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082P08LogY ^ 2) * q11EdgeS003G012082P08LogH1)) = q11EdgeS003G012082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082P08LogY ^ 2) 0 5 q11EdgeS003G012082P08LogH1 q11EdgeS003G012082P08LogH0 q11EdgeS003G012082P08LogH1_exact hBridge32
theorem q11EdgeS003G012082P08LogP0_exact : (q11EdgeS003G012082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P08LogP0 := by
  have hBridge1 : q11EdgeS003G012082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082P08LogP1_exact : (q11EdgeS003G012082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P08LogP1 := by
  have hBridge1 : q11EdgeS003G012082P08LogP1 = N3.frac (130943541860313029721721) (6558129292313901041499769) := rfl
  have hBridge2 : q11EdgeS003G012082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt4 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge8 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge10 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (130943541860313029721721 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 1 * 6558129292313901041499769 := rfl
  have hBridge15 : (q11EdgeS003G012082P08LogP0 * (q11EdgeS003G012082P08LogY ^ 2)) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130943541860313029721721 : Int) * 6558129292313901041499769 = (130943541860313029721721 : Int) * 6558129292313901041499769 := rfl
  have hBridge19 : (q11EdgeS003G012082P08LogP0 * (q11EdgeS003G012082P08LogY ^ 2)) = q11EdgeS003G012082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P08LogY ^ 2) 0 q11EdgeS003G012082P08LogP0 q11EdgeS003G012082P08LogP1 q11EdgeS003G012082P08LogP0_exact hBridge19
theorem q11EdgeS003G012082P08LogP2_exact : (q11EdgeS003G012082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P08LogP2 := by
  have hBridge1 : q11EdgeS003G012082P08LogP2 = N3.frac (17146211154923550700539293817088800726699201841) (43009059814705628494196419244121735699968827053361) := rfl
  have hBridge2 : q11EdgeS003G012082P08LogP1 = N3.frac (130943541860313029721721) (6558129292313901041499769) := rfl
  have hBridge3 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt4 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge8 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge10 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge9.trans hBridge8
  have hInt11 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43009059814705628494196419244121735699968827053361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130943541860313029721721 : Int) * (130943541860313029721721 : Int) * (43009059814705628494196419244121735699968827053361 : Int) = (17146211154923550700539293817088800726699201841 : Int) * 6558129292313901041499769 * 6558129292313901041499769 := rfl
  have hBridge15 : (q11EdgeS003G012082P08LogP1 * (q11EdgeS003G012082P08LogY ^ 2)) = N3.frac (17146211154923550700539293817088800726699201841) (43009059814705628494196419244121735699968827053361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43009059814705628494196419244121735699968827053361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43009059814705628494196419244121735699968827053361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17146211154923550700539293817088800726699201841 : Int) * 43009059814705628494196419244121735699968827053361 = (17146211154923550700539293817088800726699201841 : Int) * 43009059814705628494196419244121735699968827053361 := rfl
  have hBridge19 : (q11EdgeS003G012082P08LogP1 * (q11EdgeS003G012082P08LogY ^ 2)) = q11EdgeS003G012082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P08LogY ^ 2) 1 q11EdgeS003G012082P08LogP1 q11EdgeS003G012082P08LogP2 q11EdgeS003G012082P08LogP1_exact hBridge19
theorem q11EdgeS003G012082P08LogP3_exact : (q11EdgeS003G012082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P08LogP3 := by
  have hBridge1 : q11EdgeS003G012082P08LogP3 = N3.frac (2245185618110498179962294569607625611041924519061396837987161040888361) (282058975005701663254821347753810389413965984401691375359048701176432173609) := rfl
  have hBridge2 : q11EdgeS003G012082P08LogP2 = N3.frac (17146211154923550700539293817088800726699201841) (43009059814705628494196419244121735699968827053361) := rfl
  have hBridge3 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt4 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge8 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge10 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge9.trans hBridge8
  have hInt11 : (43009059814705628494196419244121735699968827053361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (282058975005701663254821347753810389413965984401691375359048701176432173609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17146211154923550700539293817088800726699201841 : Int) * (130943541860313029721721 : Int) * (282058975005701663254821347753810389413965984401691375359048701176432173609 : Int) = (2245185618110498179962294569607625611041924519061396837987161040888361 : Int) * 43009059814705628494196419244121735699968827053361 * 6558129292313901041499769 := rfl
  have hBridge15 : (q11EdgeS003G012082P08LogP2 * (q11EdgeS003G012082P08LogY ^ 2)) = N3.frac (2245185618110498179962294569607625611041924519061396837987161040888361) (282058975005701663254821347753810389413965984401691375359048701176432173609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (282058975005701663254821347753810389413965984401691375359048701176432173609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (282058975005701663254821347753810389413965984401691375359048701176432173609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2245185618110498179962294569607625611041924519061396837987161040888361 : Int) * 282058975005701663254821347753810389413965984401691375359048701176432173609 = (2245185618110498179962294569607625611041924519061396837987161040888361 : Int) * 282058975005701663254821347753810389413965984401691375359048701176432173609 := rfl
  have hBridge19 : (q11EdgeS003G012082P08LogP2 * (q11EdgeS003G012082P08LogY ^ 2)) = q11EdgeS003G012082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P08LogY ^ 2) 2 q11EdgeS003G012082P08LogP2 q11EdgeS003G012082P08LogP3 q11EdgeS003G012082P08LogP2_exact hBridge19
theorem q11EdgeS003G012082P08LogP4_exact : (q11EdgeS003G012082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P08LogP4 := by
  have hBridge1 : q11EdgeS003G012082P08LogP4 = N3.frac (293992556969224802362595652820169082022073225985860390982109535712434940532691556346457789281) (1849779226144926550823211005841926703301799939295580670035253355384090730837208649128002157941396321) := rfl
  have hBridge2 : q11EdgeS003G012082P08LogP3 = N3.frac (2245185618110498179962294569607625611041924519061396837987161040888361) (282058975005701663254821347753810389413965984401691375359048701176432173609) := rfl
  have hBridge3 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt4 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge8 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge10 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge9.trans hBridge8
  have hInt11 : (282058975005701663254821347753810389413965984401691375359048701176432173609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1849779226144926550823211005841926703301799939295580670035253355384090730837208649128002157941396321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2245185618110498179962294569607625611041924519061396837987161040888361 : Int) * (130943541860313029721721 : Int) * (1849779226144926550823211005841926703301799939295580670035253355384090730837208649128002157941396321 : Int) = (293992556969224802362595652820169082022073225985860390982109535712434940532691556346457789281 : Int) * 282058975005701663254821347753810389413965984401691375359048701176432173609 * 6558129292313901041499769 := rfl
  have hBridge15 : (q11EdgeS003G012082P08LogP3 * (q11EdgeS003G012082P08LogY ^ 2)) = N3.frac (293992556969224802362595652820169082022073225985860390982109535712434940532691556346457789281) (1849779226144926550823211005841926703301799939295580670035253355384090730837208649128002157941396321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1849779226144926550823211005841926703301799939295580670035253355384090730837208649128002157941396321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1849779226144926550823211005841926703301799939295580670035253355384090730837208649128002157941396321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (293992556969224802362595652820169082022073225985860390982109535712434940532691556346457789281 : Int) * 1849779226144926550823211005841926703301799939295580670035253355384090730837208649128002157941396321 = (293992556969224802362595652820169082022073225985860390982109535712434940532691556346457789281 : Int) * 1849779226144926550823211005841926703301799939295580670035253355384090730837208649128002157941396321 := rfl
  have hBridge19 : (q11EdgeS003G012082P08LogP3 * (q11EdgeS003G012082P08LogY ^ 2)) = q11EdgeS003G012082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P08LogY ^ 2) 3 q11EdgeS003G012082P08LogP3 q11EdgeS003G012082P08LogP4 q11EdgeS003G012082P08LogP3_exact hBridge19
theorem q11EdgeS003G012082P08LogP5_exact : (q11EdgeS003G012082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P08LogP5 := by
  have hBridge1 : q11EdgeS003G012082P08LogP5 = N3.frac (38496426690120151048212892442356491784576660767466287480591665124736275564022711527835209814825940875902704286672601) (12131091327294782675773755986151891773715330513008916443008238535471047923525843294777303446389946181125237964627683858949849) := rfl
  have hBridge2 : q11EdgeS003G012082P08LogP4 = N3.frac (293992556969224802362595652820169082022073225985860390982109535712434940532691556346457789281) (1849779226144926550823211005841926703301799939295580670035253355384090730837208649128002157941396321) := rfl
  have hBridge3 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt4 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge8 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge10 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge9.trans hBridge8
  have hInt11 : (1849779226144926550823211005841926703301799939295580670035253355384090730837208649128002157941396321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12131091327294782675773755986151891773715330513008916443008238535471047923525843294777303446389946181125237964627683858949849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (293992556969224802362595652820169082022073225985860390982109535712434940532691556346457789281 : Int) * (130943541860313029721721 : Int) * (12131091327294782675773755986151891773715330513008916443008238535471047923525843294777303446389946181125237964627683858949849 : Int) = (38496426690120151048212892442356491784576660767466287480591665124736275564022711527835209814825940875902704286672601 : Int) * 1849779226144926550823211005841926703301799939295580670035253355384090730837208649128002157941396321 * 6558129292313901041499769 := rfl
  have hBridge15 : (q11EdgeS003G012082P08LogP4 * (q11EdgeS003G012082P08LogY ^ 2)) = N3.frac (38496426690120151048212892442356491784576660767466287480591665124736275564022711527835209814825940875902704286672601) (12131091327294782675773755986151891773715330513008916443008238535471047923525843294777303446389946181125237964627683858949849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12131091327294782675773755986151891773715330513008916443008238535471047923525843294777303446389946181125237964627683858949849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12131091327294782675773755986151891773715330513008916443008238535471047923525843294777303446389946181125237964627683858949849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38496426690120151048212892442356491784576660767466287480591665124736275564022711527835209814825940875902704286672601 : Int) * 12131091327294782675773755986151891773715330513008916443008238535471047923525843294777303446389946181125237964627683858949849 = (38496426690120151048212892442356491784576660767466287480591665124736275564022711527835209814825940875902704286672601 : Int) * 12131091327294782675773755986151891773715330513008916443008238535471047923525843294777303446389946181125237964627683858949849 := rfl
  have hBridge19 : (q11EdgeS003G012082P08LogP4 * (q11EdgeS003G012082P08LogY ^ 2)) = q11EdgeS003G012082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P08LogY ^ 2) 4 q11EdgeS003G012082P08LogP4 q11EdgeS003G012082P08LogP5 q11EdgeS003G012082P08LogP4_exact hBridge19
theorem q11EdgeS003G012082P08LogP6_exact : (q11EdgeS003G012082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P08LogP6 := by
  have hBridge1 : q11EdgeS003G012082P08LogP6 = N3.frac (5040858459770219772945248947700061487212055438240545395653480030088305215900531254029114353278425552171531436261550991676106338100065266321) (79557265381267035586932655274988001530038179374156885467623277665694116814877070563670305098868510297323210580583317150958731278964175702396316084881) := rfl
  have hBridge2 : q11EdgeS003G012082P08LogP5 = N3.frac (38496426690120151048212892442356491784576660767466287480591665124736275564022711527835209814825940875902704286672601) (12131091327294782675773755986151891773715330513008916443008238535471047923525843294777303446389946181125237964627683858949849) := rfl
  have hBridge3 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hInt4 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge8 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge10 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge9.trans hBridge8
  have hInt11 : (12131091327294782675773755986151891773715330513008916443008238535471047923525843294777303446389946181125237964627683858949849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79557265381267035586932655274988001530038179374156885467623277665694116814877070563670305098868510297323210580583317150958731278964175702396316084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38496426690120151048212892442356491784576660767466287480591665124736275564022711527835209814825940875902704286672601 : Int) * (130943541860313029721721 : Int) * (79557265381267035586932655274988001530038179374156885467623277665694116814877070563670305098868510297323210580583317150958731278964175702396316084881 : Int) = (5040858459770219772945248947700061487212055438240545395653480030088305215900531254029114353278425552171531436261550991676106338100065266321 : Int) * 12131091327294782675773755986151891773715330513008916443008238535471047923525843294777303446389946181125237964627683858949849 * 6558129292313901041499769 := rfl
  have hBridge15 : (q11EdgeS003G012082P08LogP5 * (q11EdgeS003G012082P08LogY ^ 2)) = N3.frac (5040858459770219772945248947700061487212055438240545395653480030088305215900531254029114353278425552171531436261550991676106338100065266321) (79557265381267035586932655274988001530038179374156885467623277665694116814877070563670305098868510297323210580583317150958731278964175702396316084881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79557265381267035586932655274988001530038179374156885467623277665694116814877070563670305098868510297323210580583317150958731278964175702396316084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79557265381267035586932655274988001530038179374156885467623277665694116814877070563670305098868510297323210580583317150958731278964175702396316084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5040858459770219772945248947700061487212055438240545395653480030088305215900531254029114353278425552171531436261550991676106338100065266321 : Int) * 79557265381267035586932655274988001530038179374156885467623277665694116814877070563670305098868510297323210580583317150958731278964175702396316084881 = (5040858459770219772945248947700061487212055438240545395653480030088305215900531254029114353278425552171531436261550991676106338100065266321 : Int) * 79557265381267035586932655274988001530038179374156885467623277665694116814877070563670305098868510297323210580583317150958731278964175702396316084881 := rfl
  have hBridge19 : (q11EdgeS003G012082P08LogP5 * (q11EdgeS003G012082P08LogY ^ 2)) = q11EdgeS003G012082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P08LogY ^ 2) 5 q11EdgeS003G012082P08LogP5 q11EdgeS003G012082P08LogP6 q11EdgeS003G012082P08LogP5_exact hBridge19
def q11EdgeS003G012082P08LogPositive : QI := ⟨((39102783243 : Rat) / 137438953472), ((156411132993 : Rat) / 549755813888)⟩
theorem q11EdgeS003G012082P08LogPositive_exact : logPos q11EdgeS003G012082P08LogArgument q11EdgeS003G012082P08LogK = q11EdgeS003G012082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082P08LogArgument q11EdgeS003G012082P08LogK q11EdgeS003G012082P08LogDown q11EdgeS003G012082P08LogUp q11EdgeS003G012082P08LogY q11EdgeS003G012082P08LogH0 q11EdgeS003G012082P08LogP6 q11EdgeS003G012082P08LogPositive
    q11EdgeS003G012082P08LogDown_exact q11EdgeS003G012082P08LogUp_exact q11EdgeS003G012082P08LogY_exact q11EdgeS003G012082P08LogH0_exact q11EdgeS003G012082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P08LogDown = N3.frac (1461372846837) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082P08LogUp = N3.frac (730686423419) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G012082P08LogY = N3.frac (361861219061) (2560884474613) := rfl
  have hBridge7 : q11EdgeS003G012082P08LogH0 = N3.frac (42317391741842982638551954292630772401925063810245279885170632056657903135649856590460281823146045374853703156651073756174062732) (42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785) := rfl
  have hBridge8 : q11EdgeS003G012082P08LogP6 = N3.frac (5040858459770219772945248947700061487212055438240545395653480030088305215900531254029114353278425552171531436261550991676106338100065266321) (79557265381267035586932655274988001530038179374156885467623277665694116814877070563670305098868510297323210580583317150958731278964175702396316084881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1461372846837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1461372846836 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2560884474613 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2560884474612 rfl
  have hInt15 : (0 : Int) * 2560884474613 ≤ (361861219061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 361861219061 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G012082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (361861219061 : Int) * (42317391741842982638551954292630772401925063810245279885170632056657903135649856590460281823146045374853703156651073756174062732 : Int) * (107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205 : Int) = (15313022963185195900434668516115323230122638653545570560668987012018114450106311554273782603625247585585781738795981399623770615510608134652 : Int) * 2560884474613 * 42034231449076421971556064492016304995923620227575895475023546525407181055017047016403356441741163517598949547434924571261226785 := rfl
  have hBridge21 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogH0) = N3.frac (15313022963185195900434668516115323230122638653545570560668987012018114450106311554273782603625247585585781738795981399623770615510608134652) (107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (15313022963185195900434668516115323230122638653545570560668987012018114450106311554273782603625247585585781738795981399623770615510608134652 : Int) * (107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205 : Int) = (30626045926370391800869337032230646460245277307091141121337974024036228900212623108547565207250495171171563477591962799247541231021216269304 : Int) * 1 * 107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogH0)) = N3.frac (30626045926370391800869337032230646460245277307091141121337974024036228900212623108547565207250495171171563477591962799247541231021216269304) (107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (79557265381267035586932655274988001530038179374156885467623277665694116814877070563670305098868510297323210580583317150958731278964175702396316084881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (203736965757553045561298006992100691338130663124418808790590852246720095393431515832625357038065300013530530547907470841205702560575222632479810162137160797626053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (361861219061 : Int) * (5040858459770219772945248947700061487212055438240545395653480030088305215900531254029114353278425552171531436261550991676106338100065266321 : Int) * (203736965757553045561298006992100691338130663124418808790590852246720095393431515832625357038065300013530530547907470841205702560575222632479810162137160797626053 : Int) = (1824091187366406552981854410622871681947211043097238353828678854414773084905211040500506387863503692259522421304889062290529303170758247874580686544581 : Int) * 2560884474613 * 79557265381267035586932655274988001530038179374156885467623277665694116814877070563670305098868510297323210580583317150958731278964175702396316084881 := rfl
  have hBridge31 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogP6) = N3.frac (1824091187366406552981854410622871681947211043097238353828678854414773084905211040500506387863503692259522421304889062290529303170758247874580686544581) (203736965757553045561298006992100691338130663124418808790590852246720095393431515832625357038065300013530530547907470841205702560575222632479810162137160797626053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2560884474613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (361861219061 : Int) * (361861219061 : Int) * (6558129292313901041499769 : Int) = (130943541860313029721721 : Int) * 2560884474613 * 2560884474613 := rfl
  have hBridge36 : (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) = N3.frac (130943541860313029721721) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G012082P08LogY ^ 2) = (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogY) := pow_two q11EdgeS003G012082P08LogY
  have hBridge38 : (q11EdgeS003G012082P08LogY ^ 2) = N3.frac (130943541860313029721721) (6558129292313901041499769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6558129292313901041499769 - (130943541860313029721721 : Int) * 1) * (6558129292313901041499769 : Int) = (6427185750453588011778048 : Int) * 1 * 6558129292313901041499769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G012082P08LogY ^ 2)) = N3.frac (6427185750453588011778048) (6558129292313901041499769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (203736965757553045561298006992100691338130663124418808790590852246720095393431515832625357038065300013530530547907470841205702560575222632479810162137160797626053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6558129292313901041499769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199669031333717599667205839814926024753493887787888606832462248923713532849968449460494997306301734681610053099883669543984489194830652624388802899873650993790976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6427185750453588011778048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1824091187366406552981854410622871681947211043097238353828678854414773084905211040500506387863503692259522421304889062290529303170758247874580686544581 : Int) * 6558129292313901041499769 * (199669031333717599667205839814926024753493887787888606832462248923713532849968449460494997306301734681610053099883669543984489194830652624388802899873650993790976 : Int) = (1824091187366406552981854410622871681947211043097238353828678854414773084905211040500506387863503692259522421304889062290529303170758247874580686544581 : Int) * 203736965757553045561298006992100691338130663124418808790590852246720095393431515832625357038065300013530530547907470841205702560575222632479810162137160797626053 * (6427185750453588011778048 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogP6) / ((1 : Rat) - (q11EdgeS003G012082P08LogY ^ 2))) = N3.frac (1824091187366406552981854410622871681947211043097238353828678854414773084905211040500506387863503692259522421304889062290529303170758247874580686544581) (199669031333717599667205839814926024753493887787888606832462248923713532849968449460494997306301734681610053099883669543984489194830652624388802899873650993790976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (199669031333717599667205839814926024753493887787888606832462248923713532849968449460494997306301734681610053099883669543984489194830652624388802899873650993790976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (99834515666858799833602919907463012376746943893944303416231124461856766424984224730247498653150867340805026549941834771992244597415326312194401449936825496895488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1824091187366406552981854410622871681947211043097238353828678854414773084905211040500506387863503692259522421304889062290529303170758247874580686544581 : Int) * (99834515666858799833602919907463012376746943893944303416231124461856766424984224730247498653150867340805026549941834771992244597415326312194401449936825496895488 : Int) = (1824091187366406552981854410622871681947211043097238353828678854414773084905211040500506387863503692259522421304889062290529303170758247874580686544581 : Int) * 1 * 199669031333717599667205839814926024753493887787888606832462248923713532849968449460494997306301734681610053099883669543984489194830652624388802899873650993790976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogP6) / ((1 : Rat) - (q11EdgeS003G012082P08LogY ^ 2)))) = N3.frac (1824091187366406552981854410622871681947211043097238353828678854414773084905211040500506387863503692259522421304889062290529303170758247874580686544581) (99834515666858799833602919907463012376746943893944303416231124461856766424984224730247498653150867340805026549941834771992244597415326312194401449936825496895488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G012082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G012082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G012082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G012082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((730686423419 : Int) * 1099511627776 - (1461372846837 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G012082P08LogUp - q11EdgeS003G012082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1461372846837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1461372846837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1461372846837 : Int) = (1 : Int) * 1099511627776 * (1461372846837 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G012082P08LogUp - q11EdgeS003G012082P08LogDown) / q11EdgeS003G012082P08LogDown) = N3.frac (1) (1461372846837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (99834515666858799833602919907463012376746943893944303416231124461856766424984224730247498653150867340805026549941834771992244597415326312194401449936825496895488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((30626045926370391800869337032230646460245277307091141121337974024036228900212623108547565207250495171171563477591962799247541231021216269304 : Int) * 99834515666858799833602919907463012376746943893944303416231124461856766424984224730247498653150867340805026549941834771992244597415326312194401449936825496895488 - (1824091187366406552981854410622871681947211043097238353828678854414773084905211040500506387863503692259522421304889062290529303170758247874580686544581 : Int) * 107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205) * (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Int) = (32806547659677331126063429236750585305363469136240036593434401700716452145599565501204333800469838027052062316478110753785316769532301179735638751056198805414915377 : Int) * 107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205 * 99834515666858799833602919907463012376746943893944303416231124461856766424984224730247498653150867340805026549941834771992244597415326312194401449936825496895488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogP6) / ((1 : Rat) - (q11EdgeS003G012082P08LogY ^ 2))))) = N3.frac (32806547659677331126063429236750585305363469136240036593434401700716452145599565501204333800469838027052062316478110753785316769532301179735638751056198805414915377) (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G012082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((32806547659677331126063429236750585305363469136240036593434401700716452145599565501204333800469838027052062316478110753785316769532301179735638751056198805414915377 : Int) * 1 + (0 : Int) * 115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640) * (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Int) = (32806547659677331126063429236750585305363469136240036593434401700716452145599565501204333800469838027052062316478110753785316769532301179735638751056198805414915377 : Int) * 115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogP6) / ((1 : Rat) - (q11EdgeS003G012082P08LogY ^ 2))))) + ((q11EdgeS003G012082P08LogK : Rat) * L2.lo)) = N3.frac (32806547659677331126063429236750585305363469136240036593434401700716452145599565501204333800469838027052062316478110753785316769532301179735638751056198805414915377) (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (99834515666858799833602919907463012376746943893944303416231124461856766424984224730247498653150867340805026549941834771992244597415326312194401449936825496895488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((30626045926370391800869337032230646460245277307091141121337974024036228900212623108547565207250495171171563477591962799247541231021216269304 : Int) * 99834515666858799833602919907463012376746943893944303416231124461856766424984224730247498653150867340805026549941834771992244597415326312194401449936825496895488 + (1824091187366406552981854410622871681947211043097238353828678854414773084905211040500506387863503692259522421304889062290529303170758247874580686544581 : Int) * 107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205) * (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Int) = (32806547663890981768879828374138668993902302721538094102989022298060700299297691327335371304026007783016755845597607546999610503423423870060090303646480191332897487 : Int) * 107644810720229314544714241846711119952515427293172636578138679007521330511974697496360828654198088677701708891023580932481591034082568109205 * 99834515666858799833602919907463012376746943893944303416231124461856766424984224730247498653150867340805026549941834771992244597415326312194401449936825496895488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogP6) / ((1 : Rat) - (q11EdgeS003G012082P08LogY ^ 2))))) = N3.frac (32806547663890981768879828374138668993902302721538094102989022298060700299297691327335371304026007783016755845597607546999610503423423870060090303646480191332897487) (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1461372846837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((32806547663890981768879828374138668993902302721538094102989022298060700299297691327335371304026007783016755845597607546999610503423423870060090303646480191332897487 : Int) * 1461372846837 + (1 : Int) * 115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640) * (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Int) = (32806547663969886249584254206516703306162067441385447589181601246870974257678908752840879700762240374049970221529586081251174656267339410132782604684172442052416207 : Int) * 115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 * 1461372846837 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogP6) / ((1 : Rat) - (q11EdgeS003G012082P08LogY ^ 2))))) + ((q11EdgeS003G012082P08LogUp - q11EdgeS003G012082P08LogDown) / q11EdgeS003G012082P08LogDown)) = N3.frac (32806547663969886249584254206516703306162067441385447589181601246870974257678908752840879700762240374049970221529586081251174656267339410132782604684172442052416207) (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G012082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((32806547663969886249584254206516703306162067441385447589181601246870974257678908752840879700762240374049970221529586081251174656267339410132782604684172442052416207 : Int) * 1 + (0 : Int) * 115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640) * (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Int) = (32806547663969886249584254206516703306162067441385447589181601246870974257678908752840879700762240374049970221529586081251174656267339410132782604684172442052416207 : Int) * 115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogP6) / ((1 : Rat) - (q11EdgeS003G012082P08LogY ^ 2))))) + ((q11EdgeS003G012082P08LogUp - q11EdgeS003G012082P08LogDown) / q11EdgeS003G012082P08LogDown)) + ((q11EdgeS003G012082P08LogK : Rat) * L2.hi)) = N3.frac (32806547663969886249584254206516703306162067441385447589181601246870974257678908752840879700762240374049970221529586081251174656267339410132782604684172442052416207) (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (312822265944 : Int) * 115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 ≤ (32806547659677331126063429236750585305363469136240036593434401700716452145599565501204333800469838027052062316478110753785316769532301179735638751056198805414915377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73284248461537268493863421109213088253920301481391901554834016451473427578993234607910488165369276569779145202042448723581954175902725739862251931571150230904635392 rfl
  have hInt114 : (32806547659677331126063429236750585305363469136240036593434401700716452145599565501204333800469838027052062316478110753785316769532301179735638751056198805414915377 : Int) * 1099511627776 < ((312822265944 : Int)+1) * 115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42024617133684645313947951383906691041222418716113768890912932301971137641863544955525372779019975208850660463140370438069088334111976150722281743105883218009653247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogP6) / ((1 : Rat) - (q11EdgeS003G012082P08LogY ^ 2))))) + ((q11EdgeS003G012082P08LogK : Rat) * L2.lo))) = N3.frac (312822265944) 1099511627776 := root129_rdn_cert (312822265944 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((312822265986 : Int)-1) * 115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 < (32806547663969886249584254206516703306162067441385447589181601246870974257678908752840879700762240374049970221529586081251174656267339410132782604684172442052416207 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65335030238029809115527537961863827582654373694191799665056166235990464195804631267678888358602461195642803301834909204218533982854109669623147617525667663269855231 rfl
  have hInt118 : (32806547663969886249584254206516703306162067441385447589181601246870974257678908752840879700762240374049970221529586081251174656267339410132782604684172442052416207 : Int) * 1099511627776 ≤ (312822265986 : Int) * 115308865595221913807811372493119779295142720197505670445746948753444565220856779563435860944389251778629805665182819161651042510014701890584533674677033448914288640 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49973835357192104692283834531255951712488346503313870780690782517454101025052148295756972585786790582987002363347909957432508527160592220961386057151365785644433408 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogP6) / ((1 : Rat) - (q11EdgeS003G012082P08LogY ^ 2))))) + ((q11EdgeS003G012082P08LogUp - q11EdgeS003G012082P08LogDown) / q11EdgeS003G012082P08LogDown)) + ((q11EdgeS003G012082P08LogK : Rat) * L2.hi))) = N3.frac (312822265986) 1099511627776 := root129_rup_cert (312822265986 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G012082P08LogPositive.lo = N3.frac (39102783243) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G012082P08LogPositive.hi = N3.frac (156411132993) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (312822265944 : Int) * 137438953472 = (39102783243 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogP6) / ((1 : Rat) - (q11EdgeS003G012082P08LogY ^ 2))))) + ((q11EdgeS003G012082P08LogK : Rat) * L2.lo))) = q11EdgeS003G012082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (312822265986 : Int) * 549755813888 = (156411132993 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G012082P08LogY * q11EdgeS003G012082P08LogP6) / ((1 : Rat) - (q11EdgeS003G012082P08LogY ^ 2))))) + ((q11EdgeS003G012082P08LogUp - q11EdgeS003G012082P08LogDown) / q11EdgeS003G012082P08LogDown)) + ((q11EdgeS003G012082P08LogK : Rat) * L2.hi))) = q11EdgeS003G012082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G012082P08LogValue : QI := ⟨((39102783243 : Rat) / 137438953472), ((156411132993 : Rat) / 549755813888)⟩
theorem q11EdgeS003G012082P08LogValue_exact : logI q11EdgeS003G012082P08LogArgument = q11EdgeS003G012082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082P08LogArgument q11EdgeS003G012082P08LogK q11EdgeS003G012082P08LogPositive q11EdgeS003G012082P08LogValue q11EdgeS003G012082P08LogK_exact q11EdgeS003G012082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P08LogArgument = N3.frac (34073430519872448081710250290919933418321841) (25636259176358429956649613388488696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt7 : (0 : Int) * 25636259176358429956649613388488696025000000 < (34073430519872448081710250290919933418321841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34073430519872448081710250290919933418321840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P08LogPositive.lo = N3.frac (39102783243) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G012082P08LogPositive.hi = N3.frac (156411132993) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G012082P08LogValue.lo = N3.frac (39102783243) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G012082P08LogValue.hi = N3.frac (156411132993) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (39102783243 : Int) * 137438953472 = (39102783243 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G012082P08LogPositive.lo = q11EdgeS003G012082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156411132993 : Int) * 549755813888 = (156411132993 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G012082P08LogPositive.hi = q11EdgeS003G012082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082P08AtanMagnitude : Rat := ((5693470726751200550471 : Rat) / 1287564213350000000000)
def q11EdgeS003G012082P08AtanReduced : Rat := ((1287564213350000000000 : Rat) / 5693470726751200550471)
def q11EdgeS003G012082P08AtanRatio : Rat := ((-543213873351200550471 : Rat) / 24061447120354802201884)
def q11EdgeS003G012082P08AtanDown : Rat := ((-24822695291 : Rat) / 1099511627776)
def q11EdgeS003G012082P08AtanUp : Rat := ((-12411347645 : Rat) / 549755813888)
def q11EdgeS003G012082P08AtanIndex : Nat := 1
theorem q11EdgeS003G012082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082P08AtanArgument = q11EdgeS003G012082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082P08AtanArgument = N3.frac (5693470726751200550471) (1287564213350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (0 : Int) * 1287564213350000000000 ≤ (5693470726751200550471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5693470726751200550471 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082P08AtanMagnitude = N3.frac (5693470726751200550471) (1287564213350000000000) := rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5693470726751200550471 : Int) * 1287564213350000000000 = (5693470726751200550471 : Int) * 1287564213350000000000 := rfl
  have hBridge11 : q11EdgeS003G012082P08AtanArgument = q11EdgeS003G012082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082P08AtanMagnitude = q11EdgeS003G012082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G012082P08AtanMagnitude = N3.frac (5693470726751200550471) (1287564213350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (1 : Int) * 1287564213350000000000 < (5693470726751200550471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4405906513401200550470 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5693470726751200550471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5693470726751200550471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1287564213350000000000 * (5693470726751200550471 : Int) = (1287564213350000000000 : Int) * 1 * (5693470726751200550471 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082P08AtanMagnitude) = N3.frac (1287564213350000000000) (5693470726751200550471) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082P08AtanReduced = N3.frac (1287564213350000000000) (5693470726751200550471) := rfl
  have hInt14 : (5693470726751200550471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5693470726751200550471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1287564213350000000000 : Int) * 5693470726751200550471 = (1287564213350000000000 : Int) * 5693470726751200550471 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082P08AtanMagnitude) = q11EdgeS003G012082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082P08AtanIndex_exact : atIdx q11EdgeS003G012082P08AtanReduced = q11EdgeS003G012082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G012082P08AtanReduced = N3.frac (1287564213350000000000) (5693470726751200550471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5693470726751200550471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5693470726751200550470 rfl
  have hInt12 : (1 : Int) * 5693470726751200550471 ≤ (1287564213350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4607042980048799449529 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G012082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5693470726751200550471 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5693470726751200550470 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1287564213350000000000 : Int) * 8 < (3 : Int) * 5693470726751200550471 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6779898473453601651412 rfl
  have hBridge25 : q11EdgeS003G012082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G012082P08AtanIndex]
theorem q11EdgeS003G012082P08AtanRatio_exact : (q11EdgeS003G012082P08AtanReduced - (q11EdgeS003G012082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082P08AtanReduced * ((q11EdgeS003G012082P08AtanIndex : Rat) / 4)) = q11EdgeS003G012082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G012082P08AtanReduced = N3.frac (1287564213350000000000) (5693470726751200550471) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G012082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G012082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G012082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5693470726751200550471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22773882907004802201884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1287564213350000000000 : Int) * 4 - (1 : Int) * 5693470726751200550471) * (22773882907004802201884 : Int) = (-543213873351200550471 : Int) * 5693470726751200550471 * 4 := rfl
  have hBridge16 : (q11EdgeS003G012082P08AtanReduced - ((q11EdgeS003G012082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-543213873351200550471) (22773882907004802201884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5693470726751200550471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5693470726751200550471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1287564213350000000000 : Int) * (1 : Int) * (5693470726751200550471 : Int) = (321891053337500000000 : Int) * 5693470726751200550471 * 4 := rfl
  have hBridge22 : (q11EdgeS003G012082P08AtanReduced * ((q11EdgeS003G012082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (321891053337500000000) (5693470726751200550471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5693470726751200550471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5693470726751200550471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5693470726751200550471 + (321891053337500000000 : Int) * 1) * (5693470726751200550471 : Int) = (6015361780088700550471 : Int) * 1 * 5693470726751200550471 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082P08AtanReduced * ((q11EdgeS003G012082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6015361780088700550471) (5693470726751200550471) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22773882907004802201884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5693470726751200550471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24061447120354802201884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6015361780088700550471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-543213873351200550471 : Int) * 5693470726751200550471 * (24061447120354802201884 : Int) = (-543213873351200550471 : Int) * 22773882907004802201884 * (6015361780088700550471 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082P08AtanReduced - ((q11EdgeS003G012082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P08AtanReduced * ((q11EdgeS003G012082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-543213873351200550471) (24061447120354802201884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082P08AtanRatio = N3.frac (-543213873351200550471) (24061447120354802201884) := rfl
  have hInt35 : (24061447120354802201884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24061447120354802201884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-543213873351200550471 : Int) * 24061447120354802201884 = (-543213873351200550471 : Int) * 24061447120354802201884 := rfl
  have hBridge38 : ((q11EdgeS003G012082P08AtanReduced - ((q11EdgeS003G012082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082P08AtanReduced * ((q11EdgeS003G012082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082P08AtanDown_exact : rdn q11EdgeS003G012082P08AtanRatio = q11EdgeS003G012082P08AtanDown := by
  have hBridge1 : q11EdgeS003G012082P08AtanRatio = N3.frac (-543213873351200550471) (24061447120354802201884) := rfl
  have hInt2 : 0 < (24061447120354802201884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-24822695291 : Int) * 24061447120354802201884 ≤ (-543213873351200550471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10192233493745944645748 rfl
  have hInt4 : (-543213873351200550471 : Int) * 1099511627776 < ((-24822695291 : Int)+1) * 24061447120354802201884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13869213626608857556135 rfl
  have hBridge5 : (rdn q11EdgeS003G012082P08AtanRatio) = N3.frac (-24822695291) 1099511627776 := root129_rdn_cert (-24822695291 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-24822695291 : Int) * 1099511627776 = (-24822695291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082P08AtanRatio) = q11EdgeS003G012082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082P08AtanUp_exact : rup q11EdgeS003G012082P08AtanRatio = q11EdgeS003G012082P08AtanUp := by
  have hBridge1 : q11EdgeS003G012082P08AtanRatio = N3.frac (-543213873351200550471) (24061447120354802201884) := rfl
  have hInt2 : 0 < (24061447120354802201884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-24822695290 : Int)-1) * 24061447120354802201884 < (-543213873351200550471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10192233493745944645747 rfl
  have hInt4 : (-543213873351200550471 : Int) * 1099511627776 ≤ (-24822695290 : Int) * 24061447120354802201884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13869213626608857556136 rfl
  have hBridge5 : (rup q11EdgeS003G012082P08AtanRatio) = N3.frac (-24822695290) 1099511627776 := root129_rup_cert (-24822695290 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082P08AtanUp = N3.frac (-12411347645) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-24822695290 : Int) * 549755813888 = (-12411347645 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082P08AtanRatio) = q11EdgeS003G012082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082P08AtanH0 : Rat := ((8945976170181884199522413076967839533271736161171377745725560496128505394956857282070788748818552666925332912061304431794333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G012082P08AtanH1 : Rat := ((2466310851731796884999685721557130397860599902616224205384845856126893658294173947369651761962563547 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G012082P08AtanH2 : Rat := ((1223979431209071394383430430695190019173116816776129577925081702014558944493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G012082P08AtanH3 : Rat := ((144631328773665234194510363295149655377865539016655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G012082P08AtanH4 : Rat := ((13292638519947332419595807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G012082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082P08AtanP1 : Rat := ((616166201509833574681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G012082P08AtanP2 : Rat := ((379660787883056834966813387634006804251761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G012082P08AtanP3 : Rat := ((233934145532133778921209122899006696404851232860713340119263241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G012082P08AtanP4 : Rat := ((144142313855983475638248353044132077771686779894193916170694734086544790027071601121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G012082P08AtanP5 : Rat := ((88815622005479590438782230395224483544567553890767619248736365071119255741889265141232384482857596817401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G012082P08AtanP6 : Rat := ((54725184445849546478270515732124372386742633745715990504726525241087851324794304013294525524388425961584349014893600653824081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G012082P08AtanH6_exact : hsum (-q11EdgeS003G012082P08AtanDown ^ 2) 6 0 = q11EdgeS003G012082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24822695291 : Int) * (-24822695291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08AtanDown ^ 2) = (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) := pow_two q11EdgeS003G012082P08AtanDown
  have hBridge8 : (q11EdgeS003G012082P08AtanDown ^ 2) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P08AtanDown ^ 2)) = N3.frac (-616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082P08AtanH5_exact : hsum (-q11EdgeS003G012082P08AtanDown ^ 2) 5 1 = q11EdgeS003G012082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24822695291 : Int) * (-24822695291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08AtanDown ^ 2) = (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) := pow_two q11EdgeS003G012082P08AtanDown
  have hBridge8 : (q11EdgeS003G012082P08AtanDown ^ 2) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P08AtanDown ^ 2)) = N3.frac (-616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-616166201509833574681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH6)) = q11EdgeS003G012082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P08AtanDown ^ 2) 5 0 q11EdgeS003G012082P08AtanH6 q11EdgeS003G012082P08AtanH5 q11EdgeS003G012082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8d504bf04732d060 : q11EdgeS003G012082P08AtanH4 = N3.frac (13292638519947332419595807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanH4_exact : hsum (-q11EdgeS003G012082P08AtanDown ^ 2) 4 2 = q11EdgeS003G012082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24822695291 : Int) * (-24822695291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08AtanDown ^ 2) = (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) := pow_two q11EdgeS003G012082P08AtanDown
  have hBridge8 : (q11EdgeS003G012082P08AtanDown ^ 2) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P08AtanDown ^ 2)) = N3.frac (-616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P08AtanH4 = N3.frac (13292638519947332419595807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d504bf04732d060
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-616166201509833574681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-616166201509833574681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH5) = N3.frac (-616166201509833574681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-616166201509833574681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292638519947332419595807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH5)) = N3.frac (13292638519947332419595807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292638519947332419595807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292638519947332419595807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH5)) = q11EdgeS003G012082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P08AtanDown ^ 2) 4 1 q11EdgeS003G012082P08AtanH5 q11EdgeS003G012082P08AtanH4 q11EdgeS003G012082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0a605d6ec55f72c5 : q11EdgeS003G012082P08AtanH3 = N3.frac (144631328773665234194510363295149655377865539016655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanH3_exact : hsum (-q11EdgeS003G012082P08AtanDown ^ 2) 3 3 = q11EdgeS003G012082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24822695291 : Int) * (-24822695291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08AtanDown ^ 2) = (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) := pow_two q11EdgeS003G012082P08AtanDown
  have hBridge8 : (q11EdgeS003G012082P08AtanDown ^ 2) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P08AtanDown ^ 2)) = N3.frac (-616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P08AtanH3 = N3.frac (144631328773665234194510363295149655377865539016655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a605d6ec55f72c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P08AtanH4 = N3.frac (13292638519947332419595807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d504bf04732d060
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-616166201509833574681 : Int) * (13292638519947332419595807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8190474584879243950633591966051938295968962567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH4) = N3.frac (-8190474584879243950633591966051938295968962567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8190474584879243950633591966051938295968962567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144631328773665234194510363295149655377865539016655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH4)) = N3.frac (144631328773665234194510363295149655377865539016655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144631328773665234194510363295149655377865539016655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144631328773665234194510363295149655377865539016655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH4)) = q11EdgeS003G012082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P08AtanDown ^ 2) 3 2 q11EdgeS003G012082P08AtanH4 q11EdgeS003G012082P08AtanH3 q11EdgeS003G012082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1719b8e0969a97c4 : q11EdgeS003G012082P08AtanH2 = N3.frac (1223979431209071394383430430695190019173116816776129577925081702014558944493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanH2_exact : hsum (-q11EdgeS003G012082P08AtanDown ^ 2) 2 4 = q11EdgeS003G012082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24822695291 : Int) * (-24822695291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08AtanDown ^ 2) = (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) := pow_two q11EdgeS003G012082P08AtanDown
  have hBridge8 : (q11EdgeS003G012082P08AtanDown ^ 2) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P08AtanDown ^ 2)) = N3.frac (-616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P08AtanH2 = N3.frac (1223979431209071394383430430695190019173116816776129577925081702014558944493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1719b8e0969a97c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P08AtanH3 = N3.frac (144631328773665234194510363295149655377865539016655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0a605d6ec55f72c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-616166201509833574681 : Int) * (144631328773665234194510363295149655377865539016655 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-89116936469789203558947463930502459065904751734872010638279096245312055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH3) = N3.frac (-89116936469789203558947463930502459065904751734872010638279096245312055) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-89116936469789203558947463930502459065904751734872010638279096245312055 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223979431209071394383430430695190019173116816776129577925081702014558944493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH3)) = N3.frac (1223979431209071394383430430695190019173116816776129577925081702014558944493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223979431209071394383430430695190019173116816776129577925081702014558944493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223979431209071394383430430695190019173116816776129577925081702014558944493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH3)) = q11EdgeS003G012082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P08AtanDown ^ 2) 2 3 q11EdgeS003G012082P08AtanH3 q11EdgeS003G012082P08AtanH2 q11EdgeS003G012082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_59a49640166c0ffc : q11EdgeS003G012082P08AtanH1 = N3.frac (2466310851731796884999685721557130397860599902616224205384845856126893658294173947369651761962563547) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanH1_exact : hsum (-q11EdgeS003G012082P08AtanDown ^ 2) 1 5 = q11EdgeS003G012082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24822695291 : Int) * (-24822695291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08AtanDown ^ 2) = (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) := pow_two q11EdgeS003G012082P08AtanDown
  have hBridge8 : (q11EdgeS003G012082P08AtanDown ^ 2) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P08AtanDown ^ 2)) = N3.frac (-616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P08AtanH1 = N3.frac (2466310851731796884999685721557130397860599902616224205384845856126893658294173947369651761962563547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59a49640166c0ffc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P08AtanH2 = N3.frac (1223979431209071394383430430695190019173116816776129577925081702014558944493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1719b8e0969a97c4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-616166201509833574681 : Int) * (1223979431209071394383430430695190019173116816776129577925081702014558944493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-754174756854260166564349068702294505523820705709743903987200907770124982465887906869448449181733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH2) = N3.frac (-754174756854260166564349068702294505523820705709743903987200907770124982465887906869448449181733) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-754174756854260166564349068702294505523820705709743903987200907770124982465887906869448449181733 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466310851731796884999685721557130397860599902616224205384845856126893658294173947369651761962563547 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH2)) = N3.frac (2466310851731796884999685721557130397860599902616224205384845856126893658294173947369651761962563547) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466310851731796884999685721557130397860599902616224205384845856126893658294173947369651761962563547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466310851731796884999685721557130397860599902616224205384845856126893658294173947369651761962563547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH2)) = q11EdgeS003G012082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P08AtanDown ^ 2) 1 4 q11EdgeS003G012082P08AtanH2 q11EdgeS003G012082P08AtanH1 q11EdgeS003G012082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2ea9357be53e2a1a : q11EdgeS003G012082P08AtanH0 = N3.frac (8945976170181884199522413076967839533271736161171377745725560496128505394956857282070788748818552666925332912061304431794333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanH0_exact : hsum (-q11EdgeS003G012082P08AtanDown ^ 2) 0 6 = q11EdgeS003G012082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-24822695291 : Int) * (-24822695291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082P08AtanDown ^ 2) = (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) := pow_two q11EdgeS003G012082P08AtanDown
  have hBridge8 : (q11EdgeS003G012082P08AtanDown ^ 2) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082P08AtanDown ^ 2)) = N3.frac (-616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082P08AtanH0 = N3.frac (8945976170181884199522413076967839533271736161171377745725560496128505394956857282070788748818552666925332912061304431794333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ea9357be53e2a1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082P08AtanH1 = N3.frac (2466310851731796884999685721557130397860599902616224205384845856126893658294173947369651761962563547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_59a49640166c0ffc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-616166201509833574681 : Int) * (2466310851731796884999685721557130397860599902616224205384845856126893658294173947369651761962563547 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1519657389254063635346854022596611280694410981881726232674174284838615331497457320932400297124919000071578824265632753507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH1) = N3.frac (-1519657389254063635346854022596611280694410981881726232674174284838615331497457320932400297124919000071578824265632753507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1519657389254063635346854022596611280694410981881726232674174284838615331497457320932400297124919000071578824265632753507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945976170181884199522413076967839533271736161171377745725560496128505394956857282070788748818552666925332912061304431794333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH1)) = N3.frac (8945976170181884199522413076967839533271736161171377745725560496128505394956857282070788748818552666925332912061304431794333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945976170181884199522413076967839533271736161171377745725560496128505394956857282070788748818552666925332912061304431794333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945976170181884199522413076967839533271736161171377745725560496128505394956857282070788748818552666925332912061304431794333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082P08AtanDown ^ 2)) * q11EdgeS003G012082P08AtanH1)) = q11EdgeS003G012082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082P08AtanDown ^ 2) 0 5 q11EdgeS003G012082P08AtanH1 q11EdgeS003G012082P08AtanH0 q11EdgeS003G012082P08AtanH1_exact hBridge33
theorem q11EdgeS003G012082P08AtanP0_exact : (q11EdgeS003G012082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G012082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f0b419339c35db61 : q11EdgeS003G012082P08AtanP1 = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanP1_exact : (q11EdgeS003G012082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G012082P08AtanP1 = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0b419339c35db61
  have hBridge2 : q11EdgeS003G012082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24822695291 : Int) * (-24822695291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P08AtanDown ^ 2) = (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) := pow_two q11EdgeS003G012082P08AtanDown
  have hBridge10 : (q11EdgeS003G012082P08AtanDown ^ 2) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (616166201509833574681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P08AtanP0 * (q11EdgeS003G012082P08AtanDown ^ 2)) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (616166201509833574681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (616166201509833574681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P08AtanP0 * (q11EdgeS003G012082P08AtanDown ^ 2)) = q11EdgeS003G012082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P08AtanDown ^ 2) 0 q11EdgeS003G012082P08AtanP0 q11EdgeS003G012082P08AtanP1 q11EdgeS003G012082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f8899278d8c67889 : q11EdgeS003G012082P08AtanP2 = N3.frac (379660787883056834966813387634006804251761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanP2_exact : (q11EdgeS003G012082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G012082P08AtanP2 = N3.frac (379660787883056834966813387634006804251761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8899278d8c67889
  have hBridge2 : q11EdgeS003G012082P08AtanP1 = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0b419339c35db61
  have hBridge3 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24822695291 : Int) * (-24822695291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P08AtanDown ^ 2) = (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) := pow_two q11EdgeS003G012082P08AtanDown
  have hBridge10 : (q11EdgeS003G012082P08AtanDown ^ 2) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (616166201509833574681 : Int) * (616166201509833574681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (379660787883056834966813387634006804251761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P08AtanP1 * (q11EdgeS003G012082P08AtanDown ^ 2)) = N3.frac (379660787883056834966813387634006804251761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (379660787883056834966813387634006804251761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (379660787883056834966813387634006804251761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P08AtanP1 * (q11EdgeS003G012082P08AtanDown ^ 2)) = q11EdgeS003G012082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P08AtanDown ^ 2) 1 q11EdgeS003G012082P08AtanP1 q11EdgeS003G012082P08AtanP2 q11EdgeS003G012082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_baf3f0eaf75c488f : q11EdgeS003G012082P08AtanP3 = N3.frac (233934145532133778921209122899006696404851232860713340119263241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanP3_exact : (q11EdgeS003G012082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G012082P08AtanP3 = N3.frac (233934145532133778921209122899006696404851232860713340119263241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_baf3f0eaf75c488f
  have hBridge2 : q11EdgeS003G012082P08AtanP2 = N3.frac (379660787883056834966813387634006804251761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f8899278d8c67889
  have hBridge3 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24822695291 : Int) * (-24822695291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P08AtanDown ^ 2) = (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) := pow_two q11EdgeS003G012082P08AtanDown
  have hBridge10 : (q11EdgeS003G012082P08AtanDown ^ 2) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (379660787883056834966813387634006804251761 : Int) * (616166201509833574681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (233934145532133778921209122899006696404851232860713340119263241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P08AtanP2 * (q11EdgeS003G012082P08AtanDown ^ 2)) = N3.frac (233934145532133778921209122899006696404851232860713340119263241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (233934145532133778921209122899006696404851232860713340119263241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (233934145532133778921209122899006696404851232860713340119263241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P08AtanP2 * (q11EdgeS003G012082P08AtanDown ^ 2)) = q11EdgeS003G012082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P08AtanDown ^ 2) 2 q11EdgeS003G012082P08AtanP2 q11EdgeS003G012082P08AtanP3 q11EdgeS003G012082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_049330e62de3d67a : q11EdgeS003G012082P08AtanP4 = N3.frac (144142313855983475638248353044132077771686779894193916170694734086544790027071601121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanP4_exact : (q11EdgeS003G012082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G012082P08AtanP4 = N3.frac (144142313855983475638248353044132077771686779894193916170694734086544790027071601121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_049330e62de3d67a
  have hBridge2 : q11EdgeS003G012082P08AtanP3 = N3.frac (233934145532133778921209122899006696404851232860713340119263241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_baf3f0eaf75c488f
  have hBridge3 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24822695291 : Int) * (-24822695291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P08AtanDown ^ 2) = (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) := pow_two q11EdgeS003G012082P08AtanDown
  have hBridge10 : (q11EdgeS003G012082P08AtanDown ^ 2) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (233934145532133778921209122899006696404851232860713340119263241 : Int) * (616166201509833574681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (144142313855983475638248353044132077771686779894193916170694734086544790027071601121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P08AtanP3 * (q11EdgeS003G012082P08AtanDown ^ 2)) = N3.frac (144142313855983475638248353044132077771686779894193916170694734086544790027071601121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144142313855983475638248353044132077771686779894193916170694734086544790027071601121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (144142313855983475638248353044132077771686779894193916170694734086544790027071601121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P08AtanP3 * (q11EdgeS003G012082P08AtanDown ^ 2)) = q11EdgeS003G012082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P08AtanDown ^ 2) 3 q11EdgeS003G012082P08AtanP3 q11EdgeS003G012082P08AtanP4 q11EdgeS003G012082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2cd63419cb870905 : q11EdgeS003G012082P08AtanP5 = N3.frac (88815622005479590438782230395224483544567553890767619248736365071119255741889265141232384482857596817401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanP5_exact : (q11EdgeS003G012082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G012082P08AtanP5 = N3.frac (88815622005479590438782230395224483544567553890767619248736365071119255741889265141232384482857596817401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2cd63419cb870905
  have hBridge2 : q11EdgeS003G012082P08AtanP4 = N3.frac (144142313855983475638248353044132077771686779894193916170694734086544790027071601121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_049330e62de3d67a
  have hBridge3 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24822695291 : Int) * (-24822695291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P08AtanDown ^ 2) = (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) := pow_two q11EdgeS003G012082P08AtanDown
  have hBridge10 : (q11EdgeS003G012082P08AtanDown ^ 2) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (144142313855983475638248353044132077771686779894193916170694734086544790027071601121 : Int) * (616166201509833574681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (88815622005479590438782230395224483544567553890767619248736365071119255741889265141232384482857596817401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P08AtanP4 * (q11EdgeS003G012082P08AtanDown ^ 2)) = N3.frac (88815622005479590438782230395224483544567553890767619248736365071119255741889265141232384482857596817401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88815622005479590438782230395224483544567553890767619248736365071119255741889265141232384482857596817401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (88815622005479590438782230395224483544567553890767619248736365071119255741889265141232384482857596817401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P08AtanP4 * (q11EdgeS003G012082P08AtanDown ^ 2)) = q11EdgeS003G012082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P08AtanDown ^ 2) 4 q11EdgeS003G012082P08AtanP4 q11EdgeS003G012082P08AtanP5 q11EdgeS003G012082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b03593b3f9292fe : q11EdgeS003G012082P08AtanP6 = N3.frac (54725184445849546478270515732124372386742633745715990504726525241087851324794304013294525524388425961584349014893600653824081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanP6_exact : (q11EdgeS003G012082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G012082P08AtanP6 = N3.frac (54725184445849546478270515732124372386742633745715990504726525241087851324794304013294525524388425961584349014893600653824081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b03593b3f9292fe
  have hBridge2 : q11EdgeS003G012082P08AtanP5 = N3.frac (88815622005479590438782230395224483544567553890767619248736365071119255741889265141232384482857596817401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2cd63419cb870905
  have hBridge3 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-24822695291 : Int) * (-24822695291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (616166201509833574681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082P08AtanDown ^ 2) = (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanDown) := pow_two q11EdgeS003G012082P08AtanDown
  have hBridge10 : (q11EdgeS003G012082P08AtanDown ^ 2) = N3.frac (616166201509833574681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88815622005479590438782230395224483544567553890767619248736365071119255741889265141232384482857596817401 : Int) * (616166201509833574681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (54725184445849546478270515732124372386742633745715990504726525241087851324794304013294525524388425961584349014893600653824081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082P08AtanP5 * (q11EdgeS003G012082P08AtanDown ^ 2)) = N3.frac (54725184445849546478270515732124372386742633745715990504726525241087851324794304013294525524388425961584349014893600653824081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54725184445849546478270515732124372386742633745715990504726525241087851324794304013294525524388425961584349014893600653824081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (54725184445849546478270515732124372386742633745715990504726525241087851324794304013294525524388425961584349014893600653824081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082P08AtanP5 * (q11EdgeS003G012082P08AtanDown ^ 2)) = q11EdgeS003G012082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082P08AtanDown ^ 2) 5 q11EdgeS003G012082P08AtanP5 q11EdgeS003G012082P08AtanP6 q11EdgeS003G012082P08AtanP5_exact hBridge19
def q11EdgeS003G012082P08AtanSeries : QI := ⟨((-3489953806193170169570127350801931925138454173668711358428776502558645306396276859967592854324837462250402883490189990968131727155810606448510486620482296688579 : Rat) / (45045 * 2 ^ 520)), ((-3489953806052551006111729584552123222768126684854978295716648740306019137628101214481237435722213125643211098697792497760441318594849444286214051000353414893629 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G012082P08AtanShifted : QI := ⟨((3279379515371433789267488289841993234857523897035291452075435529718393444182925648551049110885149673025829819248017199132073564789459547604715424201489991261587213678754847149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3279379515384844277755458887762448406154758166206849300069670518440963993283262605720140164971717718973386551788719324074532930720740677194995823101481610182436765557147379283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G012082P08AtanPositive : QI := ⟨((19881993463075652652217509740102950050774674647725077257818111808231653160901439046888465782728169632513290274209133770335696284738991418212107948877133333961048154174998632877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19881993463089063140779205277989746077339280981843434707718146117436228636722913433895502010244261961123205457404246071657586496013535519501693443437679656646941297816022885971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G012082P08AtanValue : QI := ⟨((370642604219 : Rat) / 274877906944), ((741285208439 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_964da994a36f8aba : q11EdgeS003G012082P08AtanSeries.lo = N3.frac (-3489953806193170169570127350801931925138454173668711358428776502558645306396276859967592854324837462250402883490189990968131727155810606448510486620482296688579) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0668ecf3de507f2e : q11EdgeS003G012082P08AtanSeries.hi = N3.frac (-3489953806052551006111729584552123222768126684854978295716648740306019137628101214481237435722213125643211098697792497760441318594849444286214051000353414893629) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanSeries_exact : atser q11EdgeS003G012082P08AtanRatio = q11EdgeS003G012082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082P08AtanRatio q11EdgeS003G012082P08AtanDown q11EdgeS003G012082P08AtanUp q11EdgeS003G012082P08AtanH0 q11EdgeS003G012082P08AtanP6 q11EdgeS003G012082P08AtanSeries
    q11EdgeS003G012082P08AtanDown_exact q11EdgeS003G012082P08AtanUp_exact q11EdgeS003G012082P08AtanH0_exact q11EdgeS003G012082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P08AtanDown = N3.frac (-24822695291) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082P08AtanUp = N3.frac (-12411347645) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G012082P08AtanH0 = N3.frac (8945976170181884199522413076967839533271736161171377745725560496128505394956857282070788748818552666925332912061304431794333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2ea9357be53e2a1a
  have hBridge7 : q11EdgeS003G012082P08AtanP6 = N3.frac (54725184445849546478270515732124372386742633745715990504726525241087851324794304013294525524388425961584349014893600653824081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b03593b3f9292fe
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-24822695291 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24822695290 rfl
  have hBridge11 : q11EdgeS003G012082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-24822695291 : Int) * (8945976170181884199522413076967839533271736161171377745725560496128505394956857282070788748818552666925332912061304431794333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-222063240552972071532992307534606410940987963031303175412804065905584674598263676403817626603954069098722952724831458622418620439585903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanH0) = N3.frac (-222063240552972071532992307534606410940987963031303175412804065905584674598263676403817626603954069098722952724831458622418620439585903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G012082P08AtanDown) = N3.frac (24822695291) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-24822695291) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (24822695291 : Int) * (54725184445849546478270515732124372386742633745715990504726525241087851324794304013294525524388425961584349014893600653824081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1358426578243095981860651164687945075870726805508722008925075831344744046797279681774428420130315886771521967191299869815713536581102571 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G012082P08AtanDown) * q11EdgeS003G012082P08AtanP6) = N3.frac (1358426578243095981860651164687945075870726805508722008925075831344744046797279681774428420130315886771521967191299869815713536581102571) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1358426578243095981860651164687945075870726805508722008925075831344744046797279681774428420130315886771521967191299869815713536581102571 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1358426578243095981860651164687945075870726805508722008925075831344744046797279681774428420130315886771521967191299869815713536581102571 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G012082P08AtanDown) * q11EdgeS003G012082P08AtanP6) / (13 : Rat)) = N3.frac (1358426578243095981860651164687945075870726805508722008925075831344744046797279681774428420130315886771521967191299869815713536581102571) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-222063240552972071532992307534606410940987963031303175412804065905584674598263676403817626603954069098722952724831458622418620439585903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1358426578243095981860651164687945075870726805508722008925075831344744046797279681774428420130315886771521967191299869815713536581102571 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3489953806193170169570127350801931925138454173668711358428776502558645306396276859967592854324837462250402883490189990968131727155810606448510486620482296688579 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanH0) - (((-q11EdgeS003G012082P08AtanDown) * q11EdgeS003G012082P08AtanP6) / (13 : Rat))) = N3.frac (-3489953806193170169570127350801931925138454173668711358428776502558645306396276859967592854324837462250402883490189990968131727155810606448510486620482296688579) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-222063240552972071532992307534606410940987963031303175412804065905584674598263676403817626603954069098722952724831458622418620439585903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1358426578243095981860651164687945075870726805508722008925075831344744046797279681774428420130315886771521967191299869815713536581102571 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3489953806193170169560713454614707269984159861097423899052992365796469862874426084456373778080532314055706094538686901872805079923174898350687591811975255871549 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanH0) + (((-q11EdgeS003G012082P08AtanDown) * q11EdgeS003G012082P08AtanP6) / (13 : Rat))) = N3.frac (-3489953806193170169560713454614707269984159861097423899052992365796469862874426084456373778080532314055706094538686901872805079923174898350687591811975255871549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-12411347645 : Int) * 1099511627776 - (-24822695291 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G012082P08AtanUp - q11EdgeS003G012082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3489953806193170169560713454614707269984159861097423899052992365796469862874426084456373778080532314055706094538686901872805079923174898350687591811975255871549 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3489953806052551006111729584552123222768126684854978295716648740306019137628101214481237435722213125643211098697792497760441318594849444286214051000353414893629 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanH0) + (((-q11EdgeS003G012082P08AtanDown) * q11EdgeS003G012082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P08AtanUp - q11EdgeS003G012082P08AtanDown)) = N3.frac (-3489953806052551006111729584552123222768126684854978295716648740306019137628101214481237435722213125643211098697792497760441318594849444286214051000353414893629) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G012082P08AtanSeries.lo = N3.frac (-3489953806193170169570127350801931925138454173668711358428776502558645306396276859967592854324837462250402883490189990968131727155810606448510486620482296688579) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_964da994a36f8aba
  have hBridge53 : q11EdgeS003G012082P08AtanSeries.hi = N3.frac (-3489953806052551006111729584552123222768126684854978295716648740306019137628101214481237435722213125643211098697792497760441318594849444286214051000353414893629) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0668ecf3de507f2e
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3489953806193170169570127350801931925138454173668711358428776502558645306396276859967592854324837462250402883490189990968131727155810606448510486620482296688579 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3489953806193170169570127350801931925138454173668711358428776502558645306396276859967592854324837462250402883490189990968131727155810606448510486620482296688579 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanH0) - (((-q11EdgeS003G012082P08AtanDown) * q11EdgeS003G012082P08AtanP6) / (13 : Rat))) = q11EdgeS003G012082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3489953806052551006111729584552123222768126684854978295716648740306019137628101214481237435722213125643211098697792497760441318594849444286214051000353414893629 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3489953806052551006111729584552123222768126684854978295716648740306019137628101214481237435722213125643211098697792497760441318594849444286214051000353414893629 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G012082P08AtanDown * q11EdgeS003G012082P08AtanH0) + (((-q11EdgeS003G012082P08AtanDown) * q11EdgeS003G012082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G012082P08AtanUp - q11EdgeS003G012082P08AtanDown)) = q11EdgeS003G012082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b8b805e4b59f4113 : q11EdgeS003G012082P08AtanShifted.lo = N3.frac (3279379515371433789267488289841993234857523897035291452075435529718393444182925648551049110885149673025829819248017199132073564789459547604715424201489991261587213678754847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a705b60e1639db63 : q11EdgeS003G012082P08AtanShifted.hi = N3.frac (3279379515384844277755458887762448406154758166206849300069670518440963993283262605720140164971717718973386551788719324074532930720740677194995823101481610182436765557147379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanShifted_exact : atanS q11EdgeS003G012082P08AtanReduced = q11EdgeS003G012082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082P08AtanReduced q11EdgeS003G012082P08AtanRatio q11EdgeS003G012082P08AtanIndex q11EdgeS003G012082P08AtanSeries q11EdgeS003G012082P08AtanShifted
    q11EdgeS003G012082P08AtanIndex_exact q11EdgeS003G012082P08AtanRatio_exact q11EdgeS003G012082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G012082P08AtanSeries.lo = N3.frac (-3489953806193170169570127350801931925138454173668711358428776502558645306396276859967592854324837462250402883490189990968131727155810606448510486620482296688579) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_964da994a36f8aba
  have hBridge9 : q11EdgeS003G012082P08AtanSeries.hi = N3.frac (-3489953806052551006111729584552123222768126684854978295716648740306019137628101214481237435722213125643211098697792497760441318594849444286214051000353414893629) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0668ecf3de507f2e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3489953806193170169570127350801931925138454173668711358428776502558645306396276859967592854324837462250402883490189990968131727155810606448510486620482296688579 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3279379515371433789267488289841993234857523897035291452075435529718393444182925648551049110885149673025829819248017199132073564789459547604715424201489991261587213678754847149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G012082P08AtanSeries.lo) = N3.frac (3279379515371433789267488289841993234857523897035291452075435529718393444182925648551049110885149673025829819248017199132073564789459547604715424201489991261587213678754847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3489953806052551006111729584552123222768126684854978295716648740306019137628101214481237435722213125643211098697792497760441318594849444286214051000353414893629 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3279379515384844277755458887762448406154758166206849300069670518440963993283262605720140164971717718973386551788719324074532930720740677194995823101481610182436765557147379283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G012082P08AtanSeries.hi) = N3.frac (3279379515384844277755458887762448406154758166206849300069670518440963993283262605720140164971717718973386551788719324074532930720740677194995823101481610182436765557147379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G012082P08AtanShifted.lo = N3.frac (3279379515371433789267488289841993234857523897035291452075435529718393444182925648551049110885149673025829819248017199132073564789459547604715424201489991261587213678754847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8b805e4b59f4113
  have hBridge21 : q11EdgeS003G012082P08AtanShifted.hi = N3.frac (3279379515384844277755458887762448406154758166206849300069670518440963993283262605720140164971717718973386551788719324074532930720740677194995823101481610182436765557147379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a705b60e1639db63
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3279379515371433789267488289841993234857523897035291452075435529718393444182925648551049110885149673025829819248017199132073564789459547604715424201489991261587213678754847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3279379515371433789267488289841993234857523897035291452075435529718393444182925648551049110885149673025829819248017199132073564789459547604715424201489991261587213678754847149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G012082P08AtanSeries.lo) = q11EdgeS003G012082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3279379515384844277755458887762448406154758166206849300069670518440963993283262605720140164971717718973386551788719324074532930720740677194995823101481610182436765557147379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3279379515384844277755458887762448406154758166206849300069670518440963993283262605720140164971717718973386551788719324074532930720740677194995823101481610182436765557147379283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G012082P08AtanSeries.hi) = q11EdgeS003G012082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G012082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_6047c0537c39acd7 : q11EdgeS003G012082P08AtanPositive.lo = N3.frac (19881993463075652652217509740102950050774674647725077257818111808231653160901439046888465782728169632513290274209133770335696284738991418212107948877133333961048154174998632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61eff0f0e69c6bf8 : q11EdgeS003G012082P08AtanPositive.hi = N3.frac (19881993463089063140779205277989746077339280981843434707718146117436228636722913433895502010244261961123205457404246071657586496013535519501693443437679656646941297816022885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082P08AtanPositive_exact : atanP q11EdgeS003G012082P08AtanMagnitude = q11EdgeS003G012082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082P08AtanMagnitude q11EdgeS003G012082P08AtanReduced q11EdgeS003G012082P08AtanShifted q11EdgeS003G012082P08AtanPositive
    q11EdgeS003G012082P08AtanReduced_exact q11EdgeS003G012082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P08AtanMagnitude = N3.frac (5693470726751200550471) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (1 : Int) * 1287564213350000000000 < (5693470726751200550471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4405906513401200550470 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082P08AtanShifted.lo = N3.frac (3279379515371433789267488289841993234857523897035291452075435529718393444182925648551049110885149673025829819248017199132073564789459547604715424201489991261587213678754847149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8b805e4b59f4113
  have hBridge24 : q11EdgeS003G012082P08AtanShifted.hi = N3.frac (3279379515384844277755458887762448406154758166206849300069670518440963993283262605720140164971717718973386551788719324074532930720740677194995823101481610182436765557147379283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a705b60e1639db63
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3279379515384844277755458887762448406154758166206849300069670518440963993283262605720140164971717718973386551788719324074532930720740677194995823101481610182436765557147379283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19881993463075652652217509740102950050774674647725077257818111808231653160901439046888465782728169632513290274209133770335696284738991418212107948877133333961048154174998632877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P08AtanShifted.hi) = N3.frac (19881993463075652652217509740102950050774674647725077257818111808231653160901439046888465782728169632513290274209133770335696284738991418212107948877133333961048154174998632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3279379515371433789267488289841993234857523897035291452075435529718393444182925648551049110885149673025829819248017199132073564789459547604715424201489991261587213678754847149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19881993463089063140779205277989746077339280981843434707718146117436228636722913433895502010244261961123205457404246071657586496013535519501693443437679656646941297816022885971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P08AtanShifted.lo) = N3.frac (19881993463089063140779205277989746077339280981843434707718146117436228636722913433895502010244261961123205457404246071657586496013535519501693443437679656646941297816022885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082P08AtanPositive.lo = N3.frac (19881993463075652652217509740102950050774674647725077257818111808231653160901439046888465782728169632513290274209133770335696284738991418212107948877133333961048154174998632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6047c0537c39acd7
  have hBridge46 : q11EdgeS003G012082P08AtanPositive.hi = N3.frac (19881993463089063140779205277989746077339280981843434707718146117436228636722913433895502010244261961123205457404246071657586496013535519501693443437679656646941297816022885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61eff0f0e69c6bf8
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19881993463075652652217509740102950050774674647725077257818111808231653160901439046888465782728169632513290274209133770335696284738991418212107948877133333961048154174998632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19881993463075652652217509740102950050774674647725077257818111808231653160901439046888465782728169632513290274209133770335696284738991418212107948877133333961048154174998632877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082P08AtanShifted.hi) = q11EdgeS003G012082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19881993463089063140779205277989746077339280981843434707718146117436228636722913433895502010244261961123205457404246071657586496013535519501693443437679656646941297816022885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19881993463089063140779205277989746077339280981843434707718146117436228636722913433895502010244261961123205457404246071657586496013535519501693443437679656646941297816022885971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082P08AtanShifted.lo) = q11EdgeS003G012082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082P08AtanValue_exact : atanI q11EdgeS003G012082P08AtanArgument = q11EdgeS003G012082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082P08AtanArgument q11EdgeS003G012082P08AtanMagnitude q11EdgeS003G012082P08AtanPositive q11EdgeS003G012082P08AtanValue
    q11EdgeS003G012082P08AtanMagnitude_exact q11EdgeS003G012082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P08AtanArgument = N3.frac (5693470726751200550471) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (0 : Int) * 1287564213350000000000 ≤ (5693470726751200550471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5693470726751200550471 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082P08AtanPositive.lo = N3.frac (19881993463075652652217509740102950050774674647725077257818111808231653160901439046888465782728169632513290274209133770335696284738991418212107948877133333961048154174998632877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6047c0537c39acd7
  have hBridge10 : q11EdgeS003G012082P08AtanPositive.hi = N3.frac (19881993463089063140779205277989746077339280981843434707718146117436228636722913433895502010244261961123205457404246071657586496013535519501693443437679656646941297816022885971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61eff0f0e69c6bf8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1482570416876 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19881993463075652652217509740102950050774674647725077257818111808231653160901439046888465782728169632513290274209133770335696284738991418212107948877133333961048154174998632877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6895158661609196515002804244535841916285178030440305257636344101810015325657532676653698223844176914380608802064405395794891466216663334671426942400493584072957197164899991552 rfl
  have hInt13 : (19881993463075652652217509740102950050774674647725077257818111808231653160901439046888465782728169632513290274209133770335696284738991418212107948877133333961048154174998632877 : Int) * 1099511627776 < ((1482570416876 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7849829331658974538471608744824078464874686065960680086591141865779019360247323855817991907037858361505560266588188944066127665894277418337291410125850607927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G012082P08AtanPositive.lo) = N3.frac (1482570416876) 1099511627776 := root129_rdn_cert (1482570416876 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1482570416878 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19881993463089063140779205277989746077339280981843434707718146117436228636722913433895502010244261961123205457404246071657586496013535519501693443437679656646941297816022885971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6895158776082315325955369640515169190240639517042411705179339341740014674150863425802965557556280046649606766964713795568404775316890462246989634091476109213317128443444330495 rfl
  have hInt17 : (19881993463089063140779205277989746077339280981843434707718146117436228636722913433895502010244261961123205457404246071657586496013535519501693443437679656646941297816022885971 : Int) * 1099511627776 ≤ (1482570416878 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7849829217185855727519043348844751190919224579358573639048146625849020011753993106668724573325755229236562301687880544292614356794050290761728718434868082786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G012082P08AtanPositive.hi) = N3.frac (1482570416878) 1099511627776 := root129_rup_cert (1482570416878 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082P08AtanValue.lo = N3.frac (370642604219) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G012082P08AtanValue.hi = N3.frac (741285208439) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1482570416876 : Int) * 274877906944 = (370642604219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082P08AtanPositive.lo) = q11EdgeS003G012082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1482570416878 : Int) * 549755813888 = (741285208439 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082P08AtanPositive.hi) = q11EdgeS003G012082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082P08 : EV := ⟨⟨((-683479334261 : Rat) / 1099511627776), ((-170869833559 : Rat) / 274877906944)⟩, ⟨((39102783243 : Rat) / 274877906944), ((156411132993 : Rat) / 1099511627776)⟩, ⟨((370642604219 : Rat) / 274877906944), ((741285208439 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G012082P08AtU_exact : edge q11EdgeS003G012082P08U q11EdgeS003G012082Y = q11EdgeS003G012082P08 := by
  refine q11Edge082_exact q11EdgeS003G012082P08U q11EdgeS003G012082Y q11EdgeS003G012082P08LogArgument q11EdgeS003G012082P08AtanArgument q11EdgeS003G012082P08LogValue q11EdgeS003G012082P08AtanValue q11EdgeS003G012082P08
    q11EdgeS003G012082P08LogArgument_exact q11EdgeS003G012082P08AtanArgument_exact q11EdgeS003G012082P08LogValue_exact q11EdgeS003G012082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082P08U = N3.frac (5693470726751200550471) (5063226162868732645000) := rfl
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
  have hInt18 : (0 : Int) * 5063226162868732645000 ≤ (5693470726751200550471 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5693470726751200550471 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082P08LogValue.lo = N3.frac (39102783243) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G012082P08LogValue.hi = N3.frac (156411132993) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (39102783243 : Int) * (274877906944 : Int) = (39102783243 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.lo) = N3.frac (39102783243) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (156411132993 : Int) * (1099511627776 : Int) = (156411132993 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.hi) = N3.frac (156411132993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082P08AtanValue.lo = N3.frac (370642604219) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G012082P08AtanValue.hi = N3.frac (741285208439) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((39102783243 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235775123701 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.lo) - (1 : Rat)) = N3.frac (-235775123701) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1391769010033457680079524986880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5693470726751200550471 : Int) * (-235775123701 : Int) * (1391769010033457680079524986880000 : Int) = (-1342378764887786679637559318813171 : Int) * 5063226162868732645000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.lo) - (1 : Rat))) = N3.frac (-1342378764887786679637559318813171) (1391769010033457680079524986880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2174639078177277625124257792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (370642604219 : Int) * (2174639078177277625124257792 : Int) = (745665864273800197068203125 : Int) * 1012645232573746529 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082P08AtanValue.lo) = N3.frac (745665864273800197068203125) (2174639078177277625124257792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1391769010033457680079524986880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2174639078177277625124257792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1391769010033457680079524986880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1342378764887786679637559318813171 : Int) * 2174639078177277625124257792 + (745665864273800197068203125 : Int) * 1391769010033457680079524986880000) * (1391769010033457680079524986880000 : Int) = (-865152611752554553513909318813171 : Int) * 1391769010033457680079524986880000 * 2174639078177277625124257792 := rfl
  have hBridge57 : ((q11EdgeS003G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P08AtanValue.lo)) = N3.frac (-865152611752554553513909318813171) (1391769010033457680079524986880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((156411132993 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-943100494783 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.hi) - (1 : Rat)) = N3.frac (-943100494783) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5693470726751200550471 : Int) * (-943100494783 : Int) * (5567076040133830720318099947520000 : Int) = (-5369515059431583833288462063692793 : Int) * 5063226162868732645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.hi) - (1 : Rat))) = N3.frac (-5369515059431583833288462063692793) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (741285208439 : Int) * (4349278156354555250248515584 : Int) = (1491331728549612213219765625 : Int) * 1012645232573746529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082P08AtanValue.hi) = N3.frac (1491331728549612213219765625) (4349278156354555250248515584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5369515059431583833288462063692793 : Int) * 4349278156354555250248515584 + (1491331728549612213219765625 : Int) * 5567076040133830720318099947520000) * (5567076040133830720318099947520000 : Int) = (-3460610446888080200367162063692793 : Int) * 5567076040133830720318099947520000 * 4349278156354555250248515584 := rfl
  have hBridge77 : ((q11EdgeS003G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P08AtanValue.hi)) = N3.frac (-3460610446888080200367162063692793) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1391769010033457680079524986880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-683479334261 : Int) * 1391769010033457680079524986880000 ≤ (-865152611752554553513909318813171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49679256351923784332172857442304 rfl
  have hInt80 : (-865152611752554553513909318813171 : Int) * 1099511627776 < ((-683479334261 : Int)+1) * 1391769010033457680079524986880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1342089753681533895747352129437695 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P08AtanValue.lo))) = N3.frac (-683479334261) 1099511627776 := root129_rdn_cert (-683479334261 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5567076040133830720318099947520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-683479334236 : Int)-1) * 5567076040133830720318099947520000 < (-3460610446888080200367162063692793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 881058306138507483336018212421631 rfl
  have hInt84 : (-3460610446888080200367162063692793 : Int) * 1099511627776 ≤ (-683479334236 : Int) * 5567076040133830720318099947520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4686017733995323236982081735098368 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P08AtanValue.hi))) = N3.frac (-683479334236) 1099511627776 := root129_rup_cert (-683479334236 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082P08.g.lo = N3.frac (-683479334261) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-683479334261 : Int) * 1099511627776 = (-683479334261 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P08AtanValue.lo))) = q11EdgeS003G012082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082P08.g.hi = N3.frac (-170869833559) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-683479334236 : Int) * 274877906944 = (-170869833559 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082P08AtanValue.hi))) = q11EdgeS003G012082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082P08.l.lo = N3.frac (39102783243) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (39102783243 : Int) * 274877906944 = (39102783243 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.lo) = q11EdgeS003G012082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082P08.l.hi = N3.frac (156411132993) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (156411132993 : Int) * 1099511627776 = (156411132993 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082P08LogValue.hi) = q11EdgeS003G012082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082P08.a.lo = N3.frac (370642604219) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (370642604219 : Int) * 274877906944 = (370642604219 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G012082P08AtanValue.lo = q11EdgeS003G012082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082P08.a.hi = N3.frac (741285208439) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (741285208439 : Int) * 549755813888 = (741285208439 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G012082P08AtanValue.hi = q11EdgeS003G012082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082P08_exact : edge (q11EdgeS003G012082X - pinnedEdge 8) q11EdgeS003G012082Y = q11EdgeS003G012082P08 := by
  rw [q11EdgeS003G012082P08U_exact]
  exact q11EdgeS003G012082P08AtU_exact

end Li2Lean.P0.Q11Data
end
