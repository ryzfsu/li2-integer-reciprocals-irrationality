/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G020.Coordinates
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
def q11EdgeS003G020082P06U : Rat := ((1730865405757563341769 : Rat) / 1273591196524462405000)
def q11EdgeS003G020082P06LogArgument : Rat := ((3150538294965711008877834419682214700049361 : Rat) / 1622034535864611819557033574258384025000000)
def q11EdgeS003G020082P06AtanArgument : Rat := ((1730865405757563341769 : Rat) / 393247049725000000000)
theorem q11EdgeS003G020082P06U_exact : q11EdgeS003G020082X - pinnedEdge 6 = q11EdgeS003G020082P06U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 32 - (32 : Int) * 1273591196524462405000) * (1273591196524462405000 : Int) = (1730865405757563341769 : Int) * 1273591196524462405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G020082X - pinnedEdge 6) = N3.frac (1730865405757563341769) (1273591196524462405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082P06U = N3.frac (1730865405757563341769) (1273591196524462405000) := rfl
  have hInt9 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1730865405757563341769 : Int) * 1273591196524462405000 = (1730865405757563341769 : Int) * 1273591196524462405000 := rfl
  have hBridge12 : (q11EdgeS003G020082X - pinnedEdge 6) = q11EdgeS003G020082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082P06LogArgument_exact : q11EdgeS003G020082P06U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082P06LogArgument := by
  have hBridge1 : q11EdgeS003G020082P06U = N3.frac (1730865405757563341769) (1273591196524462405000) := rfl
  have hInt2 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1730865405757563341769 : Int) * (1730865405757563341769 : Int) * (1622034535864611819557033574258384025000000 : Int) = (2995895052848294386302209419682214700049361 : Int) * 1273591196524462405000 * 1273591196524462405000 := rfl
  have hBridge6 : (q11EdgeS003G020082P06U * q11EdgeS003G020082P06U) = N3.frac (2995895052848294386302209419682214700049361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06U ^ 2) = (q11EdgeS003G020082P06U * q11EdgeS003G020082P06U) := pow_two q11EdgeS003G020082P06U
  have hBridge8 : (q11EdgeS003G020082P06U ^ 2) = N3.frac (2995895052848294386302209419682214700049361) (1622034535864611819557033574258384025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt10 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64881381434584472782281342970335361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78649409945000000 : Int) * (78649409945000000 : Int) * (64881381434584472782281342970335361 : Int) = (6185729684696664903025000000000000 : Int) * 254718239304892481 * 254718239304892481 := rfl
  have hBridge14 : (q11EdgeS003G020082Y * q11EdgeS003G020082Y) = N3.frac (6185729684696664903025000000000000) (64881381434584472782281342970335361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G020082Y ^ 2) = (q11EdgeS003G020082Y * q11EdgeS003G020082Y) := pow_two q11EdgeS003G020082Y
  have hBridge16 : (q11EdgeS003G020082Y ^ 2) = N3.frac (6185729684696664903025000000000000) (64881381434584472782281342970335361) := hBridge15.trans hBridge14
  have hInt17 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64881381434584472782281342970335361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2995895052848294386302209419682214700049361 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 1622034535864611819557033574258384025000000) * (1622034535864611819557033574258384025000000 : Int) = (3150538294965711008877834419682214700049361 : Int) * 1622034535864611819557033574258384025000000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082P06U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (3150538294965711008877834419682214700049361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082P06LogArgument = N3.frac (3150538294965711008877834419682214700049361) (1622034535864611819557033574258384025000000) := rfl
  have hInt23 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3150538294965711008877834419682214700049361 : Int) * 1622034535864611819557033574258384025000000 = (3150538294965711008877834419682214700049361 : Int) * 1622034535864611819557033574258384025000000 := rfl
  have hBridge26 : ((q11EdgeS003G020082P06U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082P06AtanArgument_exact : q11EdgeS003G020082P06U / q11EdgeS003G020082Y = q11EdgeS003G020082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G020082P06U = N3.frac (1730865405757563341769) (1273591196524462405000) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1730865405757563341769 : Int) * 254718239304892481 * (393247049725000000000 : Int) = (1730865405757563341769 : Int) * 1273591196524462405000 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082P06U / q11EdgeS003G020082Y) = N3.frac (1730865405757563341769) (393247049725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082P06AtanArgument = N3.frac (1730865405757563341769) (393247049725000000000) := rfl
  have hInt10 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1730865405757563341769 : Int) * 393247049725000000000 = (1730865405757563341769 : Int) * 393247049725000000000 := rfl
  have hBridge13 : (q11EdgeS003G020082P06U / q11EdgeS003G020082Y) = q11EdgeS003G020082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082P06LogK : Int := 1
def q11EdgeS003G020082P06LogDown : Rat := ((1067811261867 : Rat) / 1099511627776)
def q11EdgeS003G020082P06LogUp : Rat := ((266952815467 : Rat) / 274877906944)
def q11EdgeS003G020082P06LogY : Rat := ((-31700365909 : Rat) / 2167322889643)
theorem q11EdgeS003G020082P06LogK_exact : logRed q11EdgeS003G020082P06LogArgument = q11EdgeS003G020082P06LogK := by
  have hBridge1 : q11EdgeS003G020082P06LogArgument = N3.frac (3150538294965711008877834419682214700049361) (1622034535864611819557033574258384025000000) := rfl
  have hInt2 : (1622034535864611819557033574258384025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (222006038464605789610028083634614339064241 : Int) * 3150538294965711008877834419682214700049361 + (-431210624947354389168458069806483646616530 : Int) * 1622034535864611819557033574258384025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082P06LogArgument.num = (3150538294965711008877834419682214700049361 : Int) ∧ q11EdgeS003G020082P06LogArgument.den = (1622034535864611819557033574258384025000000 : Nat) := N3.canonical hInt2 (222006038464605789610028083634614339064241) (-431210624947354389168458069806483646616530) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3150538294965711008877834419682214700049361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3150538294965711008877834419682214700049361 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3150538294965711008877834419682214700049361 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1622034535864611819557033574258384025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1622034535864611819557033574258384025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1622034535864611819557033574258384025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3244069071729223639114067148516768050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3150538294965711008877834419682214700049361 : Int) * 1 * (3244069071729223639114067148516768050000000 : Int) = (3150538294965711008877834419682214700049361 : Int) * 1622034535864611819557033574258384025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082P06LogArgument / pow2z (1 : Int)) = N3.frac (3150538294965711008877834419682214700049361) (3244069071729223639114067148516768050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3244069071729223639114067148516768050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3244069071729223639114067148516768049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3150538294965711008877834419682214700049361 : Int) * 3 ≤ (4 : Int) * 3244069071729223639114067148516768050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3524661402019761529822765335020428099851917 rfl
  have hBridge42 : (q11EdgeS003G020082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3244069071729223639114067148516768050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3244069071729223639114067148516768049999999 rfl
  have hInt45 : (2 : Int) * 3244069071729223639114067148516768050000000 ≤ (3150538294965711008877834419682214700049361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2963476741438685748405368962013108000148083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G020082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G020082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3150538294965711008877834419682214700049361 : Int) - (Nat.log2 1622034535864611819557033574258384025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G020082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G020082P06LogDown_exact : rdn (q11EdgeS003G020082P06LogArgument / pow2z q11EdgeS003G020082P06LogK) = q11EdgeS003G020082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G020082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P06LogArgument = N3.frac (3150538294965711008877834419682214700049361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3244069071729223639114067148516768050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3150538294965711008877834419682214700049361 : Int) * 1 * (3244069071729223639114067148516768050000000 : Int) = (3150538294965711008877834419682214700049361 : Int) * 1622034535864611819557033574258384025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P06LogArgument / pow2z q11EdgeS003G020082P06LogK) = N3.frac (3150538294965711008877834419682214700049361) (3244069071729223639114067148516768050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3244069071729223639114067148516768050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1067811261867 : Int) * 3244069071729223639114067148516768050000000 ≤ (3150538294965711008877834419682214700049361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1482907653833050102331628608939551308651136 rfl
  have hInt18 : (3150538294965711008877834419682214700049361 : Int) * 1099511627776 < ((1067811261867 : Int)+1) * 3244069071729223639114067148516768050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1761161417896173536782438539577216741348863 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082P06LogArgument / pow2z q11EdgeS003G020082P06LogK)) = N3.frac (1067811261867) 1099511627776 := root129_rdn_cert (1067811261867 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P06LogDown = N3.frac (1067811261867) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1067811261867 : Int) * 1099511627776 = (1067811261867 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082P06LogArgument / pow2z q11EdgeS003G020082P06LogK)) = q11EdgeS003G020082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P06LogUp_exact : rup (q11EdgeS003G020082P06LogArgument / pow2z q11EdgeS003G020082P06LogK) = q11EdgeS003G020082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G020082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P06LogArgument = N3.frac (3150538294965711008877834419682214700049361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3244069071729223639114067148516768050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3150538294965711008877834419682214700049361 : Int) * 1 * (3244069071729223639114067148516768050000000 : Int) = (3150538294965711008877834419682214700049361 : Int) * 1622034535864611819557033574258384025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P06LogArgument / pow2z q11EdgeS003G020082P06LogK) = N3.frac (3150538294965711008877834419682214700049361) (3244069071729223639114067148516768050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3244069071729223639114067148516768050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1067811261868 : Int)-1) * 3244069071729223639114067148516768050000000 < (3150538294965711008877834419682214700049361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1482907653833050102331628608939551308651135 rfl
  have hInt18 : (3150538294965711008877834419682214700049361 : Int) * 1099511627776 ≤ (1067811261868 : Int) * 3244069071729223639114067148516768050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1761161417896173536782438539577216741348864 rfl
  have hBridge19 : (rup (q11EdgeS003G020082P06LogArgument / pow2z q11EdgeS003G020082P06LogK)) = N3.frac (1067811261868) 1099511627776 := root129_rup_cert (1067811261868 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P06LogUp = N3.frac (266952815467) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1067811261868 : Int) * 274877906944 = (266952815467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082P06LogArgument / pow2z q11EdgeS003G020082P06LogK)) = q11EdgeS003G020082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P06LogY_exact : logCoordinate q11EdgeS003G020082P06LogDown = q11EdgeS003G020082P06LogY := by
  have hBridge1 : q11EdgeS003G020082P06LogDown = N3.frac (1067811261867) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1067811261867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-31700365909 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082P06LogDown - (1 : Rat)) = N3.frac (-31700365909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1067811261867 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2167322889643 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082P06LogDown + (1 : Rat)) = N3.frac (2167322889643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-31700365909 : Int) * 1099511627776 * (2167322889643 : Int) = (-31700365909 : Int) * 1099511627776 * (2167322889643 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082P06LogDown - (1 : Rat)) / (q11EdgeS003G020082P06LogDown + (1 : Rat))) = N3.frac (-31700365909) (2167322889643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082P06LogDown = ((q11EdgeS003G020082P06LogDown - (1 : Rat)) / (q11EdgeS003G020082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082P06LogDown = N3.frac (-31700365909) (2167322889643) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt23 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-31700365909 : Int) * 2167322889643 = (-31700365909 : Int) * 2167322889643 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082P06LogDown = q11EdgeS003G020082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082P06LogH0 : Rat := ((7924472983526682573458532375854071495175536585352575428819824967253453239825919289301148281270114517721662900911906392217527692 : Rat) / 7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785)
def q11EdgeS003G020082P06LogH1 : Rat := ((562375868979188481640763964795321756597438602644824935946166884159672623468023747267024667585786623747 : Rat) / 1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465)
def q11EdgeS003G020082P06LogH2 : Rat := ((71835862682214359801497685828999471196964971731725770234687634793063904257632 : Rat) / 359124426284548657909280366910648635548511321216476085773742240536677340276785)
def q11EdgeS003G020082P06LogH3 : Rat := ((2184750945280574369708495964935518021081278473845055 : Rat) / 15290711893688319093765251057767177072207263884147493)
def q11EdgeS003G020082P06LogH4 : Rat := ((51679217806464199527908468 : Rat) / 465031562289077872110077451)
def q11EdgeS003G020082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P06LogP1 : Rat := ((1004913198764489396281 : Rat) / 4697288507970483556667449)
def q11EdgeS003G020082P06LogP2 : Rat := ((1009850537051078172692102070302087856630961 : Rat) / 22064519327111571563874821151179187694382776167601)
def q11EdgeS003G020082P06LogP3 : Rat := ((1014812133462036483272238935111213706306057889132902657502856041 : Rat) / 103643413069133811806430120320533516752817120120195118549420560039445119849)
def q11EdgeS003G020082P06LogP4 : Rat := ((1019798107182351009246805002432314550135807500068765294850143741502428047817343783521 : Rat) / 486843013136480078783931660811588624741869022746710295934772848253576366651229678998671308842095201)
def q11EdgeS003G020082P06LogP5 : Rat := ((1024808577982587961149076439313975997956516536205303734647273124277961641604285603535030358982997646485401 : Rat) / 2286842090791711035433605509060018185361589979873116492429785354421039026854386633397004490286986914555389866572362355812249)
def q11EdgeS003G020082P06LogP6 : Rat := ((1029843666221770147440116938726296676333587141821456376999120568068346327448068075777083456421487271130036355127666071970193681 : Rat) / 10741957072619097423415709966928392010532873481075334485445221642650705160672592776609564272065383546956303606555363223606914038965308359901973782801)
theorem q11EdgeS003G020082P06LogH6_exact : hsum (q11EdgeS003G020082P06LogY ^ 2) 6 0 = q11EdgeS003G020082P06LogH6 := by
  have hBridge1 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt2 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge6 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge8 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082P06LogH5_exact : hsum (q11EdgeS003G020082P06LogY ^ 2) 5 1 = q11EdgeS003G020082P06LogH5 := by
  have hBridge1 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt2 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge6 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge8 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1004913198764489396281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4697288507970483556667449 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH6)) = q11EdgeS003G020082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P06LogY ^ 2) 5 0 q11EdgeS003G020082P06LogH6 q11EdgeS003G020082P06LogH5 q11EdgeS003G020082P06LogH6_exact hBridge32
theorem q11EdgeS003G020082P06LogH4_exact : hsum (q11EdgeS003G020082P06LogY ^ 2) 4 2 = q11EdgeS003G020082P06LogH4 := by
  have hBridge1 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt2 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge6 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge8 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P06LogH4 = N3.frac (51679217806464199527908468) (465031562289077872110077451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51670173587675319123341939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1004913198764489396281 : Int) * (1 : Int) * (51670173587675319123341939 : Int) = (1004913198764489396281 : Int) * 4697288507970483556667449 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH5) = N3.frac (1004913198764489396281) (51670173587675319123341939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51670173587675319123341939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (465031562289077872110077451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51670173587675319123341939 + (1004913198764489396281 : Int) * 9) * (465031562289077872110077451 : Int) = (51679217806464199527908468 : Int) * 9 * 51670173587675319123341939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH5)) = N3.frac (51679217806464199527908468) (465031562289077872110077451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (465031562289077872110077451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (465031562289077872110077451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (51679217806464199527908468 : Int) * 465031562289077872110077451 = (51679217806464199527908468 : Int) * 465031562289077872110077451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH5)) = q11EdgeS003G020082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P06LogY ^ 2) 4 1 q11EdgeS003G020082P06LogH5 q11EdgeS003G020082P06LogH4 q11EdgeS003G020082P06LogH5_exact hBridge32
theorem q11EdgeS003G020082P06LogH3_exact : hsum (q11EdgeS003G020082P06LogY ^ 2) 3 3 = q11EdgeS003G020082P06LogH3 := by
  have hBridge1 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt2 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge6 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge8 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P06LogH3 = N3.frac (2184750945280574369708495964935518021081278473845055) (15290711893688319093765251057767177072207263884147493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P06LogH4 = N3.frac (51679217806464199527908468) (465031562289077872110077451) := rfl
  have hInt19 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (465031562289077872110077451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2184387413384045584823607293966739581743894840592499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1004913198764489396281 : Int) * (51679217806464199527908468 : Int) * (2184387413384045584823607293966739581743894840592499 : Int) = (51933128075540697841238709825491333911947607508 : Int) * 4697288507970483556667449 * 465031562289077872110077451 := rfl
  have hBridge23 : ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH4) = N3.frac (51933128075540697841238709825491333911947607508) (2184387413384045584823607293966739581743894840592499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2184387413384045584823607293966739581743894840592499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15290711893688319093765251057767177072207263884147493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2184387413384045584823607293966739581743894840592499 + (51933128075540697841238709825491333911947607508 : Int) * 7) * (15290711893688319093765251057767177072207263884147493 : Int) = (2184750945280574369708495964935518021081278473845055 : Int) * 7 * 2184387413384045584823607293966739581743894840592499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH4)) = N3.frac (2184750945280574369708495964935518021081278473845055) (15290711893688319093765251057767177072207263884147493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15290711893688319093765251057767177072207263884147493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15290711893688319093765251057767177072207263884147493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2184750945280574369708495964935518021081278473845055 : Int) * 15290711893688319093765251057767177072207263884147493 = (2184750945280574369708495964935518021081278473845055 : Int) * 15290711893688319093765251057767177072207263884147493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH4)) = q11EdgeS003G020082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P06LogY ^ 2) 3 2 q11EdgeS003G020082P06LogH4 q11EdgeS003G020082P06LogH3 q11EdgeS003G020082P06LogH4_exact hBridge32
theorem q11EdgeS003G020082P06LogH2_exact : hsum (q11EdgeS003G020082P06LogY ^ 2) 2 4 = q11EdgeS003G020082P06LogH2 := by
  have hBridge1 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt2 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge6 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge8 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P06LogH2 = N3.frac (71835862682214359801497685828999471196964971731725770234687634793063904257632) (359124426284548657909280366910648635548511321216476085773742240536677340276785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P06LogH3 = N3.frac (2184750945280574369708495964935518021081278473845055) (15290711893688319093765251057767177072207263884147493) := rfl
  have hInt19 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15290711893688319093765251057767177072207263884147493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71824885256909731581856073382129727109702264243295217154748448107335468055357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1004913198764489396281 : Int) * (2184750945280574369708495964935518021081278473845055 : Int) * (71824885256909731581856073382129727109702264243295217154748448107335468055357 : Int) = (2195485060925643928322489373948817452541497686110615987837337145687240455 : Int) * 4697288507970483556667449 * 15290711893688319093765251057767177072207263884147493 := rfl
  have hBridge23 : ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH3) = N3.frac (2195485060925643928322489373948817452541497686110615987837337145687240455) (71824885256909731581856073382129727109702264243295217154748448107335468055357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71824885256909731581856073382129727109702264243295217154748448107335468055357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (359124426284548657909280366910648635548511321216476085773742240536677340276785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71824885256909731581856073382129727109702264243295217154748448107335468055357 + (2195485060925643928322489373948817452541497686110615987837337145687240455 : Int) * 5) * (359124426284548657909280366910648635548511321216476085773742240536677340276785 : Int) = (71835862682214359801497685828999471196964971731725770234687634793063904257632 : Int) * 5 * 71824885256909731581856073382129727109702264243295217154748448107335468055357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH3)) = N3.frac (71835862682214359801497685828999471196964971731725770234687634793063904257632) (359124426284548657909280366910648635548511321216476085773742240536677340276785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (359124426284548657909280366910648635548511321216476085773742240536677340276785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359124426284548657909280366910648635548511321216476085773742240536677340276785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71835862682214359801497685828999471196964971731725770234687634793063904257632 : Int) * 359124426284548657909280366910648635548511321216476085773742240536677340276785 = (71835862682214359801497685828999471196964971731725770234687634793063904257632 : Int) * 359124426284548657909280366910648635548511321216476085773742240536677340276785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH3)) = q11EdgeS003G020082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P06LogY ^ 2) 2 3 q11EdgeS003G020082P06LogH3 q11EdgeS003G020082P06LogH2 q11EdgeS003G020082P06LogH3_exact hBridge32
theorem q11EdgeS003G020082P06LogH1_exact : hsum (q11EdgeS003G020082P06LogY ^ 2) 1 5 = q11EdgeS003G020082P06LogH1 := by
  have hBridge1 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt2 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge6 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge8 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P06LogH1 = N3.frac (562375868979188481640763964795321756597438602644824935946166884159672623468023747267024667585786623747) (1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P06LogH2 = N3.frac (71835862682214359801497685828999471196964971731725770234687634793063904257632) (359124426284548657909280366910648635548511321216476085773742240536677340276785) := rfl
  have hInt19 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359124426284548657909280366910648635548511321216476085773742240536677340276785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1004913198764489396281 : Int) * (71835862682214359801497685828999471196964971731725770234687634793063904257632 : Int) * (1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465 : Int) = (72188806553990645322896557936895020579881372374544141504244426791919985853468023559305873166666592 : Int) * 4697288507970483556667449 * 359124426284548657909280366910648635548511321216476085773742240536677340276785 := rfl
  have hBridge23 : ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH2) = N3.frac (72188806553990645322896557936895020579881372374544141504244426791919985853468023559305873166666592) (1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465 + (72188806553990645322896557936895020579881372374544141504244426791919985853468023559305873166666592 : Int) * 3) * (1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465 : Int) = (562375868979188481640763964795321756597438602644824935946166884159672623468023747267024667585786623747 : Int) * 3 * 1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH2)) = N3.frac (562375868979188481640763964795321756597438602644824935946166884159672623468023747267024667585786623747) (1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (562375868979188481640763964795321756597438602644824935946166884159672623468023747267024667585786623747 : Int) * 1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465 = (562375868979188481640763964795321756597438602644824935946166884159672623468023747267024667585786623747 : Int) * 1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH2)) = q11EdgeS003G020082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P06LogY ^ 2) 1 4 q11EdgeS003G020082P06LogH2 q11EdgeS003G020082P06LogH1 q11EdgeS003G020082P06LogH2_exact hBridge32
theorem q11EdgeS003G020082P06LogH0_exact : hsum (q11EdgeS003G020082P06LogY ^ 2) 0 6 = q11EdgeS003G020082P06LogH0 := by
  have hBridge1 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt2 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge6 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge8 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P06LogH0 = N3.frac (7924472983526682573458532375854071495175536585352575428819824967253453239825919289301148281270114517721662900911906392217527692) (7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P06LogH1 = N3.frac (562375868979188481640763964795321756597438602644824935946166884159672623468023747267024667585786623747) (1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465) := rfl
  have hInt19 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1004913198764489396281 : Int) * (562375868979188481640763964795321756597438602644824935946166884159672623468023747267024667585786623747 : Int) * (7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785 : Int) = (565138933403835681089286961108482897627305092226782550618714184553011775469604580527722425704858787237013238670829328084907 : Int) * 4697288507970483556667449 * 1686911040517903472986323204712154584730576163817351175413987919198642110446510837730396085137859871465 := rfl
  have hBridge23 : ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH1) = N3.frac (565138933403835681089286961108482897627305092226782550618714184553011775469604580527722425704858787237013238670829328084907) (7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785 + (565138933403835681089286961108482897627305092226782550618714184553011775469604580527722425704858787237013238670829328084907 : Int) * 1) * (7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785 : Int) = (7924472983526682573458532375854071495175536585352575428819824967253453239825919289301148281270114517721662900911906392217527692 : Int) * 1 * 7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH1)) = N3.frac (7924472983526682573458532375854071495175536585352575428819824967253453239825919289301148281270114517721662900911906392217527692) (7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7924472983526682573458532375854071495175536585352575428819824967253453239825919289301148281270114517721662900911906392217527692 : Int) * 7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785 = (7924472983526682573458532375854071495175536585352575428819824967253453239825919289301148281270114517721662900911906392217527692 : Int) * 7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P06LogY ^ 2) * q11EdgeS003G020082P06LogH1)) = q11EdgeS003G020082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P06LogY ^ 2) 0 5 q11EdgeS003G020082P06LogH1 q11EdgeS003G020082P06LogH0 q11EdgeS003G020082P06LogH1_exact hBridge32
theorem q11EdgeS003G020082P06LogP0_exact : (q11EdgeS003G020082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P06LogP0 := by
  have hBridge1 : q11EdgeS003G020082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082P06LogP1_exact : (q11EdgeS003G020082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P06LogP1 := by
  have hBridge1 : q11EdgeS003G020082P06LogP1 = N3.frac (1004913198764489396281) (4697288507970483556667449) := rfl
  have hBridge2 : q11EdgeS003G020082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt4 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge8 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge10 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1004913198764489396281 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 1 * 4697288507970483556667449 := rfl
  have hBridge15 : (q11EdgeS003G020082P06LogP0 * (q11EdgeS003G020082P06LogY ^ 2)) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1004913198764489396281 : Int) * 4697288507970483556667449 = (1004913198764489396281 : Int) * 4697288507970483556667449 := rfl
  have hBridge19 : (q11EdgeS003G020082P06LogP0 * (q11EdgeS003G020082P06LogY ^ 2)) = q11EdgeS003G020082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P06LogY ^ 2) 0 q11EdgeS003G020082P06LogP0 q11EdgeS003G020082P06LogP1 q11EdgeS003G020082P06LogP0_exact hBridge19
theorem q11EdgeS003G020082P06LogP2_exact : (q11EdgeS003G020082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P06LogP2 := by
  have hBridge1 : q11EdgeS003G020082P06LogP2 = N3.frac (1009850537051078172692102070302087856630961) (22064519327111571563874821151179187694382776167601) := rfl
  have hBridge2 : q11EdgeS003G020082P06LogP1 = N3.frac (1004913198764489396281) (4697288507970483556667449) := rfl
  have hBridge3 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt4 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge8 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge10 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge9.trans hBridge8
  have hInt11 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22064519327111571563874821151179187694382776167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1004913198764489396281 : Int) * (1004913198764489396281 : Int) * (22064519327111571563874821151179187694382776167601 : Int) = (1009850537051078172692102070302087856630961 : Int) * 4697288507970483556667449 * 4697288507970483556667449 := rfl
  have hBridge15 : (q11EdgeS003G020082P06LogP1 * (q11EdgeS003G020082P06LogY ^ 2)) = N3.frac (1009850537051078172692102070302087856630961) (22064519327111571563874821151179187694382776167601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22064519327111571563874821151179187694382776167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22064519327111571563874821151179187694382776167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1009850537051078172692102070302087856630961 : Int) * 22064519327111571563874821151179187694382776167601 = (1009850537051078172692102070302087856630961 : Int) * 22064519327111571563874821151179187694382776167601 := rfl
  have hBridge19 : (q11EdgeS003G020082P06LogP1 * (q11EdgeS003G020082P06LogY ^ 2)) = q11EdgeS003G020082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P06LogY ^ 2) 1 q11EdgeS003G020082P06LogP1 q11EdgeS003G020082P06LogP2 q11EdgeS003G020082P06LogP1_exact hBridge19
theorem q11EdgeS003G020082P06LogP3_exact : (q11EdgeS003G020082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P06LogP3 := by
  have hBridge1 : q11EdgeS003G020082P06LogP3 = N3.frac (1014812133462036483272238935111213706306057889132902657502856041) (103643413069133811806430120320533516752817120120195118549420560039445119849) := rfl
  have hBridge2 : q11EdgeS003G020082P06LogP2 = N3.frac (1009850537051078172692102070302087856630961) (22064519327111571563874821151179187694382776167601) := rfl
  have hBridge3 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt4 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge8 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge10 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge9.trans hBridge8
  have hInt11 : (22064519327111571563874821151179187694382776167601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (103643413069133811806430120320533516752817120120195118549420560039445119849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1009850537051078172692102070302087856630961 : Int) * (1004913198764489396281 : Int) * (103643413069133811806430120320533516752817120120195118549420560039445119849 : Int) = (1014812133462036483272238935111213706306057889132902657502856041 : Int) * 22064519327111571563874821151179187694382776167601 * 4697288507970483556667449 := rfl
  have hBridge15 : (q11EdgeS003G020082P06LogP2 * (q11EdgeS003G020082P06LogY ^ 2)) = N3.frac (1014812133462036483272238935111213706306057889132902657502856041) (103643413069133811806430120320533516752817120120195118549420560039445119849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (103643413069133811806430120320533516752817120120195118549420560039445119849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (103643413069133811806430120320533516752817120120195118549420560039445119849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1014812133462036483272238935111213706306057889132902657502856041 : Int) * 103643413069133811806430120320533516752817120120195118549420560039445119849 = (1014812133462036483272238935111213706306057889132902657502856041 : Int) * 103643413069133811806430120320533516752817120120195118549420560039445119849 := rfl
  have hBridge19 : (q11EdgeS003G020082P06LogP2 * (q11EdgeS003G020082P06LogY ^ 2)) = q11EdgeS003G020082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P06LogY ^ 2) 2 q11EdgeS003G020082P06LogP2 q11EdgeS003G020082P06LogP3 q11EdgeS003G020082P06LogP2_exact hBridge19
theorem q11EdgeS003G020082P06LogP4_exact : (q11EdgeS003G020082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P06LogP4 := by
  have hBridge1 : q11EdgeS003G020082P06LogP4 = N3.frac (1019798107182351009246805002432314550135807500068765294850143741502428047817343783521) (486843013136480078783931660811588624741869022746710295934772848253576366651229678998671308842095201) := rfl
  have hBridge2 : q11EdgeS003G020082P06LogP3 = N3.frac (1014812133462036483272238935111213706306057889132902657502856041) (103643413069133811806430120320533516752817120120195118549420560039445119849) := rfl
  have hBridge3 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt4 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge8 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge10 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge9.trans hBridge8
  have hInt11 : (103643413069133811806430120320533516752817120120195118549420560039445119849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (486843013136480078783931660811588624741869022746710295934772848253576366651229678998671308842095201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1014812133462036483272238935111213706306057889132902657502856041 : Int) * (1004913198764489396281 : Int) * (486843013136480078783931660811588624741869022746710295934772848253576366651229678998671308842095201 : Int) = (1019798107182351009246805002432314550135807500068765294850143741502428047817343783521 : Int) * 103643413069133811806430120320533516752817120120195118549420560039445119849 * 4697288507970483556667449 := rfl
  have hBridge15 : (q11EdgeS003G020082P06LogP3 * (q11EdgeS003G020082P06LogY ^ 2)) = N3.frac (1019798107182351009246805002432314550135807500068765294850143741502428047817343783521) (486843013136480078783931660811588624741869022746710295934772848253576366651229678998671308842095201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (486843013136480078783931660811588624741869022746710295934772848253576366651229678998671308842095201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (486843013136480078783931660811588624741869022746710295934772848253576366651229678998671308842095201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019798107182351009246805002432314550135807500068765294850143741502428047817343783521 : Int) * 486843013136480078783931660811588624741869022746710295934772848253576366651229678998671308842095201 = (1019798107182351009246805002432314550135807500068765294850143741502428047817343783521 : Int) * 486843013136480078783931660811588624741869022746710295934772848253576366651229678998671308842095201 := rfl
  have hBridge19 : (q11EdgeS003G020082P06LogP3 * (q11EdgeS003G020082P06LogY ^ 2)) = q11EdgeS003G020082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P06LogY ^ 2) 3 q11EdgeS003G020082P06LogP3 q11EdgeS003G020082P06LogP4 q11EdgeS003G020082P06LogP3_exact hBridge19
theorem q11EdgeS003G020082P06LogP5_exact : (q11EdgeS003G020082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P06LogP5 := by
  have hBridge1 : q11EdgeS003G020082P06LogP5 = N3.frac (1024808577982587961149076439313975997956516536205303734647273124277961641604285603535030358982997646485401) (2286842090791711035433605509060018185361589979873116492429785354421039026854386633397004490286986914555389866572362355812249) := rfl
  have hBridge2 : q11EdgeS003G020082P06LogP4 = N3.frac (1019798107182351009246805002432314550135807500068765294850143741502428047817343783521) (486843013136480078783931660811588624741869022746710295934772848253576366651229678998671308842095201) := rfl
  have hBridge3 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt4 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge8 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge10 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge9.trans hBridge8
  have hInt11 : (486843013136480078783931660811588624741869022746710295934772848253576366651229678998671308842095201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2286842090791711035433605509060018185361589979873116492429785354421039026854386633397004490286986914555389866572362355812249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1019798107182351009246805002432314550135807500068765294850143741502428047817343783521 : Int) * (1004913198764489396281 : Int) * (2286842090791711035433605509060018185361589979873116492429785354421039026854386633397004490286986914555389866572362355812249 : Int) = (1024808577982587961149076439313975997956516536205303734647273124277961641604285603535030358982997646485401 : Int) * 486843013136480078783931660811588624741869022746710295934772848253576366651229678998671308842095201 * 4697288507970483556667449 := rfl
  have hBridge15 : (q11EdgeS003G020082P06LogP4 * (q11EdgeS003G020082P06LogY ^ 2)) = N3.frac (1024808577982587961149076439313975997956516536205303734647273124277961641604285603535030358982997646485401) (2286842090791711035433605509060018185361589979873116492429785354421039026854386633397004490286986914555389866572362355812249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2286842090791711035433605509060018185361589979873116492429785354421039026854386633397004490286986914555389866572362355812249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2286842090791711035433605509060018185361589979873116492429785354421039026854386633397004490286986914555389866572362355812249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1024808577982587961149076439313975997956516536205303734647273124277961641604285603535030358982997646485401 : Int) * 2286842090791711035433605509060018185361589979873116492429785354421039026854386633397004490286986914555389866572362355812249 = (1024808577982587961149076439313975997956516536205303734647273124277961641604285603535030358982997646485401 : Int) * 2286842090791711035433605509060018185361589979873116492429785354421039026854386633397004490286986914555389866572362355812249 := rfl
  have hBridge19 : (q11EdgeS003G020082P06LogP4 * (q11EdgeS003G020082P06LogY ^ 2)) = q11EdgeS003G020082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P06LogY ^ 2) 4 q11EdgeS003G020082P06LogP4 q11EdgeS003G020082P06LogP5 q11EdgeS003G020082P06LogP4_exact hBridge19
theorem q11EdgeS003G020082P06LogP6_exact : (q11EdgeS003G020082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P06LogP6 := by
  have hBridge1 : q11EdgeS003G020082P06LogP6 = N3.frac (1029843666221770147440116938726296676333587141821456376999120568068346327448068075777083456421487271130036355127666071970193681) (10741957072619097423415709966928392010532873481075334485445221642650705160672592776609564272065383546956303606555363223606914038965308359901973782801) := rfl
  have hBridge2 : q11EdgeS003G020082P06LogP5 = N3.frac (1024808577982587961149076439313975997956516536205303734647273124277961641604285603535030358982997646485401) (2286842090791711035433605509060018185361589979873116492429785354421039026854386633397004490286986914555389866572362355812249) := rfl
  have hBridge3 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hInt4 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge8 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge10 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge9.trans hBridge8
  have hInt11 : (2286842090791711035433605509060018185361589979873116492429785354421039026854386633397004490286986914555389866572362355812249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10741957072619097423415709966928392010532873481075334485445221642650705160672592776609564272065383546956303606555363223606914038965308359901973782801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1024808577982587961149076439313975997956516536205303734647273124277961641604285603535030358982997646485401 : Int) * (1004913198764489396281 : Int) * (10741957072619097423415709966928392010532873481075334485445221642650705160672592776609564272065383546956303606555363223606914038965308359901973782801 : Int) = (1029843666221770147440116938726296676333587141821456376999120568068346327448068075777083456421487271130036355127666071970193681 : Int) * 2286842090791711035433605509060018185361589979873116492429785354421039026854386633397004490286986914555389866572362355812249 * 4697288507970483556667449 := rfl
  have hBridge15 : (q11EdgeS003G020082P06LogP5 * (q11EdgeS003G020082P06LogY ^ 2)) = N3.frac (1029843666221770147440116938726296676333587141821456376999120568068346327448068075777083456421487271130036355127666071970193681) (10741957072619097423415709966928392010532873481075334485445221642650705160672592776609564272065383546956303606555363223606914038965308359901973782801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10741957072619097423415709966928392010532873481075334485445221642650705160672592776609564272065383546956303606555363223606914038965308359901973782801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10741957072619097423415709966928392010532873481075334485445221642650705160672592776609564272065383546956303606555363223606914038965308359901973782801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1029843666221770147440116938726296676333587141821456376999120568068346327448068075777083456421487271130036355127666071970193681 : Int) * 10741957072619097423415709966928392010532873481075334485445221642650705160672592776609564272065383546956303606555363223606914038965308359901973782801 = (1029843666221770147440116938726296676333587141821456376999120568068346327448068075777083456421487271130036355127666071970193681 : Int) * 10741957072619097423415709966928392010532873481075334485445221642650705160672592776609564272065383546956303606555363223606914038965308359901973782801 := rfl
  have hBridge19 : (q11EdgeS003G020082P06LogP5 * (q11EdgeS003G020082P06LogY ^ 2)) = q11EdgeS003G020082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P06LogY ^ 2) 5 q11EdgeS003G020082P06LogP5 q11EdgeS003G020082P06LogP6 q11EdgeS003G020082P06LogP5_exact hBridge19
def q11EdgeS003G020082P06LogPositive : QI := ⟨((364978529627 : Rat) / 549755813888), ((91244632407 : Rat) / 137438953472)⟩
theorem q11EdgeS003G020082P06LogPositive_exact : logPos q11EdgeS003G020082P06LogArgument q11EdgeS003G020082P06LogK = q11EdgeS003G020082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082P06LogArgument q11EdgeS003G020082P06LogK q11EdgeS003G020082P06LogDown q11EdgeS003G020082P06LogUp q11EdgeS003G020082P06LogY q11EdgeS003G020082P06LogH0 q11EdgeS003G020082P06LogP6 q11EdgeS003G020082P06LogPositive
    q11EdgeS003G020082P06LogDown_exact q11EdgeS003G020082P06LogUp_exact q11EdgeS003G020082P06LogY_exact q11EdgeS003G020082P06LogH0_exact q11EdgeS003G020082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P06LogDown = N3.frac (1067811261867) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082P06LogUp = N3.frac (266952815467) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G020082P06LogY = N3.frac (-31700365909) (2167322889643) := rfl
  have hBridge7 : q11EdgeS003G020082P06LogH0 = N3.frac (7924472983526682573458532375854071495175536585352575428819824967253453239825919289301148281270114517721662900911906392217527692) (7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785) := rfl
  have hBridge8 : q11EdgeS003G020082P06LogP6 = N3.frac (1029843666221770147440116938726296676333587141821456376999120568068346327448068075777083456421487271130036355127666071970193681) (10741957072619097423415709966928392010532873481075334485445221642650705160672592776609564272065383546956303606555363223606914038965308359901973782801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1067811261867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067811261866 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2167322889643 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2167322889642 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-31700365909 : Int) * 1 < (0 : Int) * 2167322889643 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31700365908 rfl
  have hBridge16 : q11EdgeS003G020082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G020082P06LogY) = N3.frac (31700365909) (2167322889643) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-31700365909) (2167322889643))
  have hInt18 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-31700365909 : Int) * (7924472983526682573458532375854071495175536585352575428819824967253453239825919289301148281270114517721662900911906392217527692 : Int) * (17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755 : Int) = (-251208693213780766843529247952697182784511237941093050869111035495268410446303172933147629410129081478109778974857842408051697759740252028 : Int) * 2167322889643 * 7923907844593278737777443088892963012277909280260348646269206253068900228050449684720620558844409658934425887673235562889442785 := rfl
  have hBridge22 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogH0) = N3.frac (-251208693213780766843529247952697182784511237941093050869111035495268410446303172933147629410129081478109778974857842408051697759740252028) (17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-251208693213780766843529247952697182784511237941093050869111035495268410446303172933147629410129081478109778974857842408051697759740252028 : Int) * (17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755 : Int) = (-502417386427561533687058495905394365569022475882186101738222070990536820892606345866295258820258162956219557949715684816103395519480504056 : Int) * 1 * 17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogH0)) = N3.frac (-502417386427561533687058495905394365569022475882186101738222070990536820892606345866295258820258162956219557949715684816103395519480504056) (17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10741957072619097423415709966928392010532873481075334485445221642650705160672592776609564272065383546956303606555363223606914038965308359901973782801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23281289443049883421983872416765638537127581845248318411967906295936329442940536378034449618523878892820444710013592379247188488084196412413290851159490974430043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31700365909 : Int) * (1029843666221770147440116938726296676333587141821456376999120568068346327448068075777083456421487271130036355127666071970193681 : Int) * (23281289443049883421983872416765638537127581845248318411967906295936329442940536378034449618523878892820444710013592379247188488084196412413290851159490974430043 : Int) = (32646421048296177215544586623372537040265252942277643898153573378974519900640088197275085085391602224808044378019682890619868229299621029 : Int) * 2167322889643 * 10741957072619097423415709966928392010532873481075334485445221642650705160672592776609564272065383546956303606555363223606914038965308359901973782801 := rfl
  have hBridge32 : ((-q11EdgeS003G020082P06LogY) * q11EdgeS003G020082P06LogP6) = N3.frac (32646421048296177215544586623372537040265252942277643898153573378974519900640088197275085085391602224808044378019682890619868229299621029) (23281289443049883421983872416765638537127581845248318411967906295936329442940536378034449618523878892820444710013592379247188488084196412413290851159490974430043) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2167322889643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-31700365909 : Int) * (-31700365909 : Int) * (4697288507970483556667449 : Int) = (1004913198764489396281 : Int) * 2167322889643 * 2167322889643 := rfl
  have hBridge37 : (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) = N3.frac (1004913198764489396281) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G020082P06LogY ^ 2) = (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogY) := pow_two q11EdgeS003G020082P06LogY
  have hBridge39 : (q11EdgeS003G020082P06LogY ^ 2) = N3.frac (1004913198764489396281) (4697288507970483556667449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4697288507970483556667449 - (1004913198764489396281 : Int) * 1) * (4697288507970483556667449 : Int) = (4696283594771719067271168 : Int) * 1 * 4697288507970483556667449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G020082P06LogY ^ 2)) = N3.frac (4696283594771719067271168) (4697288507970483556667449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (23281289443049883421983872416765638537127581845248318411967906295936329442940536378034449618523878892820444710013592379247188488084196412413290851159490974430043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4697288507970483556667449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (23276308766430621310440336876995629061937798885358645625935570770661765082519799831290766730750190605484136969959522410014476584837189320721894184799187004030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4696283594771719067271168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (32646421048296177215544586623372537040265252942277643898153573378974519900640088197275085085391602224808044378019682890619868229299621029 : Int) * 4697288507970483556667449 * (23276308766430621310440336876995629061937798885358645625935570770661765082519799831290766730750190605484136969959522410014476584837189320721894184799187004030976 : Int) = (32646421048296177215544586623372537040265252942277643898153573378974519900640088197275085085391602224808044378019682890619868229299621029 : Int) * 23281289443049883421983872416765638537127581845248318411967906295936329442940536378034449618523878892820444710013592379247188488084196412413290851159490974430043 * (4696283594771719067271168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G020082P06LogY) * q11EdgeS003G020082P06LogP6) / ((1 : Rat) - (q11EdgeS003G020082P06LogY ^ 2))) = N3.frac (32646421048296177215544586623372537040265252942277643898153573378974519900640088197275085085391602224808044378019682890619868229299621029) (23276308766430621310440336876995629061937798885358645625935570770661765082519799831290766730750190605484136969959522410014476584837189320721894184799187004030976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23276308766430621310440336876995629061937798885358645625935570770661765082519799831290766730750190605484136969959522410014476584837189320721894184799187004030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (11638154383215310655220168438497814530968899442679322812967785385330882541259899915645383365375095302742068484979761205007238292418594660360947092399593502015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (32646421048296177215544586623372537040265252942277643898153573378974519900640088197275085085391602224808044378019682890619868229299621029 : Int) * (11638154383215310655220168438497814530968899442679322812967785385330882541259899915645383365375095302742068484979761205007238292418594660360947092399593502015488 : Int) = (32646421048296177215544586623372537040265252942277643898153573378974519900640088197275085085391602224808044378019682890619868229299621029 : Int) * 1 * 23276308766430621310440336876995629061937798885358645625935570770661765082519799831290766730750190605484136969959522410014476584837189320721894184799187004030976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G020082P06LogY) * q11EdgeS003G020082P06LogP6) / ((1 : Rat) - (q11EdgeS003G020082P06LogY ^ 2)))) = N3.frac (32646421048296177215544586623372537040265252942277643898153573378974519900640088197275085085391602224808044378019682890619868229299621029) (11638154383215310655220168438497814530968899442679322812967785385330882541259899915645383365375095302742068484979761205007238292418594660360947092399593502015488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G020082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G020082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G020082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G020082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((266952815467 : Int) * 1099511627776 - (1067811261867 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G020082P06LogUp - q11EdgeS003G020082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1067811261867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1067811261867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1067811261867 : Int) = (1 : Int) * 1099511627776 * (1067811261867 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G020082P06LogUp - q11EdgeS003G020082P06LogDown) / q11EdgeS003G020082P06LogDown) = N3.frac (1) (1067811261867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11638154383215310655220168438497814530968899442679322812967785385330882541259899915645383365375095302742068484979761205007238292418594660360947092399593502015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (640098491076842086037109264117379799203289469347362754713228196193198539769294495360496085095630241650813766673886866275398106083022706319852090081977642610851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-502417386427561533687058495905394365569022475882186101738222070990536820892606345866295258820258162956219557949715684816103395519480504056 : Int) * 11638154383215310655220168438497814530968899442679322812967785385330882541259899915645383365375095302742068484979761205007238292418594660360947092399593502015488 - (32646421048296177215544586623372537040265252942277643898153573378974519900640088197275085085391602224808044378019682890619868229299621029 : Int) * 17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755) * (640098491076842086037109264117379799203289469347362754713228196193198539769294495360496085095630241650813766673886866275398106083022706319852090081977642610851840 : Int) = (-18726147060379687118372485332075708619296261828331175925731488730303649531609943381352687302051560339890827536192883301669669598611325053885030582713028344838003 : Int) * 17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755 * 11638154383215310655220168438497814530968899442679322812967785385330882541259899915645383365375095302742068484979761205007238292418594660360947092399593502015488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P06LogY) * q11EdgeS003G020082P06LogP6) / ((1 : Rat) - (q11EdgeS003G020082P06LogY ^ 2))))) = N3.frac (-18726147060379687118372485332075708619296261828331175925731488730303649531609943381352687302051560339890827536192883301669669598611325053885030582713028344838003) (640098491076842086037109264117379799203289469347362754713228196193198539769294495360496085095630241650813766673886866275398106083022706319852090081977642610851840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G020082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (640098491076842086037109264117379799203289469347362754713228196193198539769294495360496085095630241650813766673886866275398106083022706319852090081977642610851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (61044549091037949184142042552698116226509997305618548842737979525871137597016763244676216611445449986535431544674574496784029587080259925828179367254032384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18726147060379687118372485332075708619296261828331175925731488730303649531609943381352687302051560339890827536192883301669669598611325053885030582713028344838003 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 640098491076842086037109264117379799203289469347362754713228196193198539769294495360496085095630241650813766673886866275398106083022706319852090081977642610851840) * (61044549091037949184142042552698116226509997305618548842737979525871137597016763244676216611445449986535431544674574496784029587080259925828179367254032384000000000000000000000 : Int) = (40526992541333076073355134185033623736178730740135289186353790178140515414230701878483623836846582728441154216268269838925595787125301795311218534052090015845195320207679488253 : Int) * 640098491076842086037109264117379799203289469347362754713228196193198539769294495360496085095630241650813766673886866275398106083022706319852090081977642610851840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P06LogY) * q11EdgeS003G020082P06LogP6) / ((1 : Rat) - (q11EdgeS003G020082P06LogY ^ 2))))) + ((q11EdgeS003G020082P06LogK : Rat) * L2.lo)) = N3.frac (40526992541333076073355134185033623736178730740135289186353790178140515414230701878483623836846582728441154216268269838925595787125301795311218534052090015845195320207679488253) (61044549091037949184142042552698116226509997305618548842737979525871137597016763244676216611445449986535431544674574496784029587080259925828179367254032384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11638154383215310655220168438497814530968899442679322812967785385330882541259899915645383365375095302742068484979761205007238292418594660360947092399593502015488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (213366163692280695345703088039126599734429823115787584904409398731066179923098165120165361698543413883604588891295622091799368694340902106617363360659214203617280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-502417386427561533687058495905394365569022475882186101738222070990536820892606345866295258820258162956219557949715684816103395519480504056 : Int) * 11638154383215310655220168438497814530968899442679322812967785385330882541259899915645383365375095302742068484979761205007238292418594660360947092399593502015488 + (32646421048296177215544586623372537040265252942277643898153573378974519900640088197275085085391602224808044378019682890619868229299621029 : Int) * 17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755) * (213366163692280695345703088039126599734429823115787584904409398731066179923098165120165361698543413883604588891295622091799368694340902106617363360659214203617280 : Int) = (-6242049020126562372789631408586798679934183974600868315552353184159999663593715496093666701620829976729709092277830075141646904576580962922354132402601795508271 : Int) * 17173666847008740648015559622843476313698476029068465167386819347689253579034362295074273654742819462838219987123182233912978791324317575755 * 11638154383215310655220168438497814530968899442679322812967785385330882541259899915645383365375095302742068484979761205007238292418594660360947092399593502015488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P06LogY) * q11EdgeS003G020082P06LogP6) / ((1 : Rat) - (q11EdgeS003G020082P06LogY ^ 2))))) = N3.frac (-6242049020126562372789631408586798679934183974600868315552353184159999663593715496093666701620829976729709092277830075141646904576580962922354132402601795508271) (213366163692280695345703088039126599734429823115787584904409398731066179923098165120165361698543413883604588891295622091799368694340902106617363360659214203617280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (213366163692280695345703088039126599734429823115787584904409398731066179923098165120165361698543413883604588891295622091799368694340902106617363360659214203617280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1067811261867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (640098491076842086037109264117379799203289469347362754713228196193198539769294495360496085095630241650813766673886866275398106083022706319852090081977642610851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6242049020126562372789631408586798679934183974600868315552353184159999663593715496093666701620829976729709092277830075141646904576580962922354132402601795508271 : Int) * 1067811261867 + (1 : Int) * 213366163692280695345703088039126599734429823115787584904409398731066179923098165120165361698543413883604588891295622091799368694340902106617363360659214203617280) * (640098491076842086037109264117379799203289469347362754713228196193198539769294495360496085095630241650813766673886866275398106083022706319852090081977642610851840 : Int) = (-18726147059780238026628027369049303816783878549982379188384945748380207306678763576950634849202323776127312989524507838155474432541338339535888891034765823281293 : Int) * 213366163692280695345703088039126599734429823115787584904409398731066179923098165120165361698543413883604588891295622091799368694340902106617363360659214203617280 * 1067811261867 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P06LogY) * q11EdgeS003G020082P06LogP6) / ((1 : Rat) - (q11EdgeS003G020082P06LogY ^ 2))))) + ((q11EdgeS003G020082P06LogUp - q11EdgeS003G020082P06LogDown) / q11EdgeS003G020082P06LogDown)) = N3.frac (-18726147059780238026628027369049303816783878549982379188384945748380207306678763576950634849202323776127312989524507838155474432541338339535888891034765823281293) (640098491076842086037109264117379799203289469347362754713228196193198539769294495360496085095630241650813766673886866275398106083022706319852090081977642610851840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G020082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (640098491076842086037109264117379799203289469347362754713228196193198539769294495360496085095630241650813766673886866275398106083022706319852090081977642610851840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (61044549091037949184142042552698116226509997305618548842737979525871137597016763244676216611445449986535431544674574496784029587080259925828179367254032384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-18726147059780238026628027369049303816783878549982379188384945748380207306678763576950634849202323776127312989524507838155474432541338339535888891034765823281293 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 640098491076842086037109264117379799203289469347362754713228196193198539769294495360496085095630241650813766673886866275398106083022706319852090081977642610851840) * (61044549091037949184142042552698116226509997305618548842737979525871137597016763244676216611445449986535431544674574496784029587080259925828179367254032384000000000000000000000 : Int) = (40526992541390243993695153072944776279108331698240965507054419646225881184536755803100938270194144665689766680387609372270342275004470647223196282709439147226855980959210864387 : Int) * 640098491076842086037109264117379799203289469347362754713228196193198539769294495360496085095630241650813766673886866275398106083022706319852090081977642610851840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P06LogY) * q11EdgeS003G020082P06LogP6) / ((1 : Rat) - (q11EdgeS003G020082P06LogY ^ 2))))) + ((q11EdgeS003G020082P06LogUp - q11EdgeS003G020082P06LogDown) / q11EdgeS003G020082P06LogDown)) + ((q11EdgeS003G020082P06LogK : Rat) * L2.hi)) = N3.frac (40526992541390243993695153072944776279108331698240965507054419646225881184536755803100938270194144665689766680387609372270342275004470647223196282709439147226855980959210864387) (61044549091037949184142042552698116226509997305618548842737979525871137597016763244676216611445449986535431544674574496784029587080259925828179367254032384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (61044549091037949184142042552698116226509997305618548842737979525871137597016763244676216611445449986535431544674574496784029587080259925828179367254032384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (729957059254 : Int) * 61044549091037949184142042552698116226509997305618548842737979525871137597016763244676216611445449986535431544674574496784029587080259925828179367254032384000000000000000000000 ≤ (40526992541333076073355134185033623736178730740135289186353790178140515414230701878483623836846582728441154216268269838925595787125301795311218534052090015845195320207679488253 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6441321432528056720774567529050029314981663028365996631882303082465315781103846325035392121243337130891786800070033115514113106411083484082034298905457414203220504742700515328 rfl
  have hInt115 : (40526992541333076073355134185033623736178730740135289186353790178140515414230701878483623836846582728441154216268269838925595787125301795311218534052090015845195320207679488253 : Int) * 1099511627776 < ((729957059254 : Int)+1) * 61044549091037949184142042552698116226509997305618548842737979525871137597016763244676216611445449986535431544674574496784029587080259925828179367254032384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54603227658509892463367475023648086911528334277252552210855676443405821815912916919640824490202112855643644744604541381269916480669176441746145068348574969796779495257299484671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P06LogY) * q11EdgeS003G020082P06LogP6) / ((1 : Rat) - (q11EdgeS003G020082P06LogY ^ 2))))) + ((q11EdgeS003G020082P06LogK : Rat) * L2.lo))) = N3.frac (729957059254) 1099511627776 := root129_rdn_cert (729957059254 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (61044549091037949184142042552698116226509997305618548842737979525871137597016763244676216611445449986535431544674574496784029587080259925828179367254032384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((729957059256 : Int)-1) * 61044549091037949184142042552698116226509997305618548842737979525871137597016763244676216611445449986535431544674574496784029587080259925828179367254032384000000000000000000000 < (40526992541390243993695153072944776279108331698240965507054419646225881184536755803100938270194144665689766680387609372270342275004470647223196282709439147226855980959210864387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8253565491112974378409145917119182309373018521675159031517883790155654547303673563956057894999744365613759885305899284814081887026567855987596842240822047183199362574358413311 rfl
  have hInt119 : (40526992541390243993695153072944776279108331698240965507054419646225881184536755803100938270194144665689766680387609372270342275004470647223196282709439147226855980959210864387 : Int) * 1099511627776 ≤ (729957059256 : Int) * 61044549091037949184142042552698116226509997305618548842737979525871137597016763244676216611445449986535431544674574496784029587080259925828179367254032384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52790983599924974805732896635578933917136978783943389811220095735715483049713089680720158716445705620921671659368675211969947700053692069840582525013210336816800637425641586688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P06LogY) * q11EdgeS003G020082P06LogP6) / ((1 : Rat) - (q11EdgeS003G020082P06LogY ^ 2))))) + ((q11EdgeS003G020082P06LogUp - q11EdgeS003G020082P06LogDown) / q11EdgeS003G020082P06LogDown)) + ((q11EdgeS003G020082P06LogK : Rat) * L2.hi))) = N3.frac (729957059256) 1099511627776 := root129_rup_cert (729957059256 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G020082P06LogPositive.lo = N3.frac (364978529627) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G020082P06LogPositive.hi = N3.frac (91244632407) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (729957059254 : Int) * 549755813888 = (364978529627 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G020082P06LogY) * q11EdgeS003G020082P06LogP6) / ((1 : Rat) - (q11EdgeS003G020082P06LogY ^ 2))))) + ((q11EdgeS003G020082P06LogK : Rat) * L2.lo))) = q11EdgeS003G020082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (729957059256 : Int) * 137438953472 = (91244632407 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G020082P06LogY * q11EdgeS003G020082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G020082P06LogY) * q11EdgeS003G020082P06LogP6) / ((1 : Rat) - (q11EdgeS003G020082P06LogY ^ 2))))) + ((q11EdgeS003G020082P06LogUp - q11EdgeS003G020082P06LogDown) / q11EdgeS003G020082P06LogDown)) + ((q11EdgeS003G020082P06LogK : Rat) * L2.hi))) = q11EdgeS003G020082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G020082P06LogValue : QI := ⟨((364978529627 : Rat) / 549755813888), ((91244632407 : Rat) / 137438953472)⟩
theorem q11EdgeS003G020082P06LogValue_exact : logI q11EdgeS003G020082P06LogArgument = q11EdgeS003G020082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082P06LogArgument q11EdgeS003G020082P06LogK q11EdgeS003G020082P06LogPositive q11EdgeS003G020082P06LogValue q11EdgeS003G020082P06LogK_exact q11EdgeS003G020082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P06LogArgument = N3.frac (3150538294965711008877834419682214700049361) (1622034535864611819557033574258384025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt7 : (0 : Int) * 1622034535864611819557033574258384025000000 < (3150538294965711008877834419682214700049361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3150538294965711008877834419682214700049360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P06LogPositive.lo = N3.frac (364978529627) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G020082P06LogPositive.hi = N3.frac (91244632407) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G020082P06LogValue.lo = N3.frac (364978529627) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G020082P06LogValue.hi = N3.frac (91244632407) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (364978529627 : Int) * 549755813888 = (364978529627 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G020082P06LogPositive.lo = q11EdgeS003G020082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (91244632407 : Int) * 137438953472 = (91244632407 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G020082P06LogPositive.hi = q11EdgeS003G020082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082P06AtanMagnitude : Rat := ((1730865405757563341769 : Rat) / 393247049725000000000)
def q11EdgeS003G020082P06AtanReduced : Rat := ((393247049725000000000 : Rat) / 1730865405757563341769)
def q11EdgeS003G020082P06AtanRatio : Rat := ((-157877206857563341769 : Rat) / 7316708672755253367076)
def q11EdgeS003G020082P06AtanDown : Rat := ((-23724851223 : Rat) / 1099511627776)
def q11EdgeS003G020082P06AtanUp : Rat := ((-11862425611 : Rat) / 549755813888)
def q11EdgeS003G020082P06AtanIndex : Nat := 1
theorem q11EdgeS003G020082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082P06AtanArgument = q11EdgeS003G020082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082P06AtanArgument = N3.frac (1730865405757563341769) (393247049725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (0 : Int) * 393247049725000000000 ≤ (1730865405757563341769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1730865405757563341769 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082P06AtanMagnitude = N3.frac (1730865405757563341769) (393247049725000000000) := rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1730865405757563341769 : Int) * 393247049725000000000 = (1730865405757563341769 : Int) * 393247049725000000000 := rfl
  have hBridge11 : q11EdgeS003G020082P06AtanArgument = q11EdgeS003G020082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082P06AtanMagnitude = q11EdgeS003G020082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G020082P06AtanMagnitude = N3.frac (1730865405757563341769) (393247049725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (1 : Int) * 393247049725000000000 < (1730865405757563341769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1337618356032563341768 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1730865405757563341769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1730865405757563341769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 393247049725000000000 * (1730865405757563341769 : Int) = (393247049725000000000 : Int) * 1 * (1730865405757563341769 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082P06AtanMagnitude) = N3.frac (393247049725000000000) (1730865405757563341769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082P06AtanReduced = N3.frac (393247049725000000000) (1730865405757563341769) := rfl
  have hInt14 : (1730865405757563341769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1730865405757563341769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (393247049725000000000 : Int) * 1730865405757563341769 = (393247049725000000000 : Int) * 1730865405757563341769 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082P06AtanMagnitude) = q11EdgeS003G020082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082P06AtanIndex_exact : atIdx q11EdgeS003G020082P06AtanReduced = q11EdgeS003G020082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G020082P06AtanReduced = N3.frac (393247049725000000000) (1730865405757563341769) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1730865405757563341769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1730865405757563341768 rfl
  have hInt12 : (1 : Int) * 1730865405757563341769 ≤ (393247049725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1415110992042436658231 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G020082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1730865405757563341769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1730865405757563341768 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (393247049725000000000 : Int) * 8 < (3 : Int) * 1730865405757563341769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2046619819472690025306 rfl
  have hBridge25 : q11EdgeS003G020082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G020082P06AtanIndex]
theorem q11EdgeS003G020082P06AtanRatio_exact : (q11EdgeS003G020082P06AtanReduced - (q11EdgeS003G020082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082P06AtanReduced * ((q11EdgeS003G020082P06AtanIndex : Rat) / 4)) = q11EdgeS003G020082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G020082P06AtanReduced = N3.frac (393247049725000000000) (1730865405757563341769) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G020082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G020082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G020082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1730865405757563341769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6923461623030253367076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((393247049725000000000 : Int) * 4 - (1 : Int) * 1730865405757563341769) * (6923461623030253367076 : Int) = (-157877206857563341769 : Int) * 1730865405757563341769 * 4 := rfl
  have hBridge16 : (q11EdgeS003G020082P06AtanReduced - ((q11EdgeS003G020082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-157877206857563341769) (6923461623030253367076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1730865405757563341769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1730865405757563341769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393247049725000000000 : Int) * (1 : Int) * (1730865405757563341769 : Int) = (98311762431250000000 : Int) * 1730865405757563341769 * 4 := rfl
  have hBridge22 : (q11EdgeS003G020082P06AtanReduced * ((q11EdgeS003G020082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (98311762431250000000) (1730865405757563341769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1730865405757563341769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1730865405757563341769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1730865405757563341769 + (98311762431250000000 : Int) * 1) * (1730865405757563341769 : Int) = (1829177168188813341769 : Int) * 1 * 1730865405757563341769 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082P06AtanReduced * ((q11EdgeS003G020082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1829177168188813341769) (1730865405757563341769) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6923461623030253367076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1730865405757563341769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7316708672755253367076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1829177168188813341769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-157877206857563341769 : Int) * 1730865405757563341769 * (7316708672755253367076 : Int) = (-157877206857563341769 : Int) * 6923461623030253367076 * (1829177168188813341769 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082P06AtanReduced - ((q11EdgeS003G020082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P06AtanReduced * ((q11EdgeS003G020082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-157877206857563341769) (7316708672755253367076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082P06AtanRatio = N3.frac (-157877206857563341769) (7316708672755253367076) := rfl
  have hInt35 : (7316708672755253367076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7316708672755253367076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-157877206857563341769 : Int) * 7316708672755253367076 = (-157877206857563341769 : Int) * 7316708672755253367076 := rfl
  have hBridge38 : ((q11EdgeS003G020082P06AtanReduced - ((q11EdgeS003G020082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P06AtanReduced * ((q11EdgeS003G020082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082P06AtanDown_exact : rdn q11EdgeS003G020082P06AtanRatio = q11EdgeS003G020082P06AtanDown := by
  have hBridge1 : q11EdgeS003G020082P06AtanRatio = N3.frac (-157877206857563341769) (7316708672755253367076) := rfl
  have hInt2 : 0 < (7316708672755253367076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-23724851223 : Int) * 7316708672755253367076 ≤ (-157877206857563341769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2464439940088505158204 rfl
  have hInt4 : (-157877206857563341769 : Int) * 1099511627776 < ((-23724851223 : Int)+1) * 7316708672755253367076 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4852268732666748208871 rfl
  have hBridge5 : (rdn q11EdgeS003G020082P06AtanRatio) = N3.frac (-23724851223) 1099511627776 := root129_rdn_cert (-23724851223 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-23724851223 : Int) * 1099511627776 = (-23724851223 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082P06AtanRatio) = q11EdgeS003G020082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082P06AtanUp_exact : rup q11EdgeS003G020082P06AtanRatio = q11EdgeS003G020082P06AtanUp := by
  have hBridge1 : q11EdgeS003G020082P06AtanRatio = N3.frac (-157877206857563341769) (7316708672755253367076) := rfl
  have hInt2 : 0 < (7316708672755253367076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-23724851222 : Int)-1) * 7316708672755253367076 < (-157877206857563341769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2464439940088505158203 rfl
  have hInt4 : (-157877206857563341769 : Int) * 1099511627776 ≤ (-23724851222 : Int) * 7316708672755253367076 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4852268732666748208872 rfl
  have hBridge5 : (rup q11EdgeS003G020082P06AtanRatio) = N3.frac (-23724851222) 1099511627776 := root129_rup_cert (-23724851222 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P06AtanUp = N3.frac (-11862425611) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-23724851222 : Int) * 549755813888 = (-11862425611 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082P06AtanRatio) = q11EdgeS003G020082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082P06AtanH0 : Rat := ((994011953557019167090287648956082443213516711559752790492297420757514084761605802485462797837280506917729005555753262766317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G020082P06AtanH1 : Rat := ((822125355085136193252930397582037667549948682884524549453667642748907183279927970853647663783647401 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G020082P06AtanH2 : Rat := ((136001995532985242363063622723578763304691871014568321180003708144616558157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G020082P06AtanH3 : Rat := ((16070698460794873008055182265034051223649390683111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G020082P06AtanH4 : Rat := ((13293118198670939560406375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G020082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P06AtanP1 : Rat := ((562868565553484595729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G020082P06AtanP2 : Rat := ((316821022088237385601519915479294565041441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G020082P06AtanP3 : Rat := ((178328594239995035941835825380592954944174662804233868016605489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G020082P06AtanP4 : Rat := ((100375560037035401377549084968798761967403776791560018220672403673294117138047356481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G020082P06AtanP5 : Rat := ((56498247494673789495750584072564833913178593964529871640428078574796527794094511462370031351343433069649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G020082P06AtanP6 : Rat := ((31801087523612790710571714314624382722993343272110272915716403943549563888916095815747583876103322392790253297278646264929121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G020082P06AtanH6_exact : hsum (-q11EdgeS003G020082P06AtanDown ^ 2) 6 0 = q11EdgeS003G020082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23724851223 : Int) * (-23724851223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06AtanDown ^ 2) = (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) := pow_two q11EdgeS003G020082P06AtanDown
  have hBridge8 : (q11EdgeS003G020082P06AtanDown ^ 2) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P06AtanDown ^ 2)) = N3.frac (-562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082P06AtanH5_exact : hsum (-q11EdgeS003G020082P06AtanDown ^ 2) 5 1 = q11EdgeS003G020082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23724851223 : Int) * (-23724851223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06AtanDown ^ 2) = (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) := pow_two q11EdgeS003G020082P06AtanDown
  have hBridge8 : (q11EdgeS003G020082P06AtanDown ^ 2) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P06AtanDown ^ 2)) = N3.frac (-562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-562868565553484595729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH6)) = q11EdgeS003G020082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P06AtanDown ^ 2) 5 0 q11EdgeS003G020082P06AtanH6 q11EdgeS003G020082P06AtanH5 q11EdgeS003G020082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3ece49449df1c8c1 : q11EdgeS003G020082P06AtanH4 = N3.frac (13293118198670939560406375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanH4_exact : hsum (-q11EdgeS003G020082P06AtanDown ^ 2) 4 2 = q11EdgeS003G020082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23724851223 : Int) * (-23724851223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06AtanDown ^ 2) = (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) := pow_two q11EdgeS003G020082P06AtanDown
  have hBridge8 : (q11EdgeS003G020082P06AtanDown ^ 2) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P06AtanDown ^ 2)) = N3.frac (-562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P06AtanH4 = N3.frac (13293118198670939560406375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ece49449df1c8c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-562868565553484595729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-562868565553484595729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH5) = N3.frac (-562868565553484595729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-562868565553484595729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293118198670939560406375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH5)) = N3.frac (13293118198670939560406375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293118198670939560406375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293118198670939560406375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH5)) = q11EdgeS003G020082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P06AtanDown ^ 2) 4 1 q11EdgeS003G020082P06AtanH5 q11EdgeS003G020082P06AtanH4 q11EdgeS003G020082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e3064770adc7102f : q11EdgeS003G020082P06AtanH3 = N3.frac (16070698460794873008055182265034051223649390683111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanH3_exact : hsum (-q11EdgeS003G020082P06AtanDown ^ 2) 3 3 = q11EdgeS003G020082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23724851223 : Int) * (-23724851223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06AtanDown ^ 2) = (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) := pow_two q11EdgeS003G020082P06AtanDown
  have hBridge8 : (q11EdgeS003G020082P06AtanDown ^ 2) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P06AtanDown ^ 2)) = N3.frac (-562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P06AtanH3 = N3.frac (16070698460794873008055182265034051223649390683111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e3064770adc7102f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P06AtanH4 = N3.frac (13293118198670939560406375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ece49449df1c8c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-562868565553484595729 : Int) * (13293118198670939560406375 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-831364263579870312192984977865998937981041375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH4) = N3.frac (-831364263579870312192984977865998937981041375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-831364263579870312192984977865998937981041375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16070698460794873008055182265034051223649390683111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH4)) = N3.frac (16070698460794873008055182265034051223649390683111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16070698460794873008055182265034051223649390683111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16070698460794873008055182265034051223649390683111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH4)) = q11EdgeS003G020082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P06AtanDown ^ 2) 3 2 q11EdgeS003G020082P06AtanH4 q11EdgeS003G020082P06AtanH3 q11EdgeS003G020082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c85dbe3c23a7a22f : q11EdgeS003G020082P06AtanH2 = N3.frac (136001995532985242363063622723578763304691871014568321180003708144616558157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanH2_exact : hsum (-q11EdgeS003G020082P06AtanDown ^ 2) 2 4 = q11EdgeS003G020082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23724851223 : Int) * (-23724851223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06AtanDown ^ 2) = (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) := pow_two q11EdgeS003G020082P06AtanDown
  have hBridge8 : (q11EdgeS003G020082P06AtanDown ^ 2) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P06AtanDown ^ 2)) = N3.frac (-562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P06AtanH2 = N3.frac (136001995532985242363063622723578763304691871014568321180003708144616558157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c85dbe3c23a7a22f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P06AtanH3 = N3.frac (16070698460794873008055182265034051223649390683111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e3064770adc7102f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-562868565553484595729 : Int) * (16070698460794873008055182265034051223649390683111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-9045690990070202970056966725192482804877808970867719071993870983032919 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH3) = N3.frac (-9045690990070202970056966725192482804877808970867719071993870983032919) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-9045690990070202970056966725192482804877808970867719071993870983032919 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136001995532985242363063622723578763304691871014568321180003708144616558157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH3)) = N3.frac (136001995532985242363063622723578763304691871014568321180003708144616558157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136001995532985242363063622723578763304691871014568321180003708144616558157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136001995532985242363063622723578763304691871014568321180003708144616558157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH3)) = q11EdgeS003G020082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P06AtanDown ^ 2) 2 3 q11EdgeS003G020082P06AtanH3 q11EdgeS003G020082P06AtanH2 q11EdgeS003G020082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2e207c8c7a167777 : q11EdgeS003G020082P06AtanH1 = N3.frac (822125355085136193252930397582037667549948682884524549453667642748907183279927970853647663783647401) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanH1_exact : hsum (-q11EdgeS003G020082P06AtanDown ^ 2) 1 5 = q11EdgeS003G020082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23724851223 : Int) * (-23724851223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06AtanDown ^ 2) = (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) := pow_two q11EdgeS003G020082P06AtanDown
  have hBridge8 : (q11EdgeS003G020082P06AtanDown ^ 2) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P06AtanDown ^ 2)) = N3.frac (-562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P06AtanH1 = N3.frac (822125355085136193252930397582037667549948682884524549453667642748907183279927970853647663783647401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e207c8c7a167777
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P06AtanH2 = N3.frac (136001995532985242363063622723578763304691871014568321180003708144616558157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c85dbe3c23a7a22f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-562868565553484595729 : Int) * (136001995532985242363063622723578763304691871014568321180003708144616558157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-76551248138062823050986431079965524030852740928922325314458754215803715206213635064246562311453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH2) = N3.frac (-76551248138062823050986431079965524030852740928922325314458754215803715206213635064246562311453) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-76551248138062823050986431079965524030852740928922325314458754215803715206213635064246562311453 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822125355085136193252930397582037667549948682884524549453667642748907183279927970853647663783647401 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH2)) = N3.frac (822125355085136193252930397582037667549948682884524549453667642748907183279927970853647663783647401) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822125355085136193252930397582037667549948682884524549453667642748907183279927970853647663783647401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822125355085136193252930397582037667549948682884524549453667642748907183279927970853647663783647401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH2)) = q11EdgeS003G020082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P06AtanDown ^ 2) 1 4 q11EdgeS003G020082P06AtanH2 q11EdgeS003G020082P06AtanH1 q11EdgeS003G020082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_21a4d1d70c07a748 : q11EdgeS003G020082P06AtanH0 = N3.frac (994011953557019167090287648956082443213516711559752790492297420757514084761605802485462797837280506917729005555753262766317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanH0_exact : hsum (-q11EdgeS003G020082P06AtanDown ^ 2) 0 6 = q11EdgeS003G020082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-23724851223 : Int) * (-23724851223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P06AtanDown ^ 2) = (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) := pow_two q11EdgeS003G020082P06AtanDown
  have hBridge8 : (q11EdgeS003G020082P06AtanDown ^ 2) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P06AtanDown ^ 2)) = N3.frac (-562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P06AtanH0 = N3.frac (994011953557019167090287648956082443213516711559752790492297420757514084761605802485462797837280506917729005555753262766317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21a4d1d70c07a748
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P06AtanH1 = N3.frac (822125355085136193252930397582037667549948682884524549453667642748907183279927970853647663783647401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2e207c8c7a167777
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-562868565553484595729 : Int) * (822125355085136193252930397582037667549948682884524549453667642748907183279927970853647663783647401 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-154249506440639927241232265077128403420018679498261947506431510635249714878057446950663175572558185093715653754522183443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH1) = N3.frac (-154249506440639927241232265077128403420018679498261947506431510635249714878057446950663175572558185093715653754522183443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-154249506440639927241232265077128403420018679498261947506431510635249714878057446950663175572558185093715653754522183443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994011953557019167090287648956082443213516711559752790492297420757514084761605802485462797837280506917729005555753262766317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH1)) = N3.frac (994011953557019167090287648956082443213516711559752790492297420757514084761605802485462797837280506917729005555753262766317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994011953557019167090287648956082443213516711559752790492297420757514084761605802485462797837280506917729005555753262766317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994011953557019167090287648956082443213516711559752790492297420757514084761605802485462797837280506917729005555753262766317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P06AtanDown ^ 2)) * q11EdgeS003G020082P06AtanH1)) = q11EdgeS003G020082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P06AtanDown ^ 2) 0 5 q11EdgeS003G020082P06AtanH1 q11EdgeS003G020082P06AtanH0 q11EdgeS003G020082P06AtanH1_exact hBridge33
theorem q11EdgeS003G020082P06AtanP0_exact : (q11EdgeS003G020082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G020082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_352b48f6e0afafc6 : q11EdgeS003G020082P06AtanP1 = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanP1_exact : (q11EdgeS003G020082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G020082P06AtanP1 = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_352b48f6e0afafc6
  have hBridge2 : q11EdgeS003G020082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23724851223 : Int) * (-23724851223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P06AtanDown ^ 2) = (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) := pow_two q11EdgeS003G020082P06AtanDown
  have hBridge10 : (q11EdgeS003G020082P06AtanDown ^ 2) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (562868565553484595729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P06AtanP0 * (q11EdgeS003G020082P06AtanDown ^ 2)) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (562868565553484595729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (562868565553484595729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P06AtanP0 * (q11EdgeS003G020082P06AtanDown ^ 2)) = q11EdgeS003G020082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P06AtanDown ^ 2) 0 q11EdgeS003G020082P06AtanP0 q11EdgeS003G020082P06AtanP1 q11EdgeS003G020082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_09c2011edecdf7db : q11EdgeS003G020082P06AtanP2 = N3.frac (316821022088237385601519915479294565041441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanP2_exact : (q11EdgeS003G020082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G020082P06AtanP2 = N3.frac (316821022088237385601519915479294565041441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09c2011edecdf7db
  have hBridge2 : q11EdgeS003G020082P06AtanP1 = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_352b48f6e0afafc6
  have hBridge3 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23724851223 : Int) * (-23724851223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P06AtanDown ^ 2) = (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) := pow_two q11EdgeS003G020082P06AtanDown
  have hBridge10 : (q11EdgeS003G020082P06AtanDown ^ 2) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (562868565553484595729 : Int) * (562868565553484595729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (316821022088237385601519915479294565041441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P06AtanP1 * (q11EdgeS003G020082P06AtanDown ^ 2)) = N3.frac (316821022088237385601519915479294565041441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (316821022088237385601519915479294565041441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (316821022088237385601519915479294565041441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P06AtanP1 * (q11EdgeS003G020082P06AtanDown ^ 2)) = q11EdgeS003G020082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P06AtanDown ^ 2) 1 q11EdgeS003G020082P06AtanP1 q11EdgeS003G020082P06AtanP2 q11EdgeS003G020082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3ca58f1aab791546 : q11EdgeS003G020082P06AtanP3 = N3.frac (178328594239995035941835825380592954944174662804233868016605489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanP3_exact : (q11EdgeS003G020082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G020082P06AtanP3 = N3.frac (178328594239995035941835825380592954944174662804233868016605489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ca58f1aab791546
  have hBridge2 : q11EdgeS003G020082P06AtanP2 = N3.frac (316821022088237385601519915479294565041441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_09c2011edecdf7db
  have hBridge3 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23724851223 : Int) * (-23724851223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P06AtanDown ^ 2) = (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) := pow_two q11EdgeS003G020082P06AtanDown
  have hBridge10 : (q11EdgeS003G020082P06AtanDown ^ 2) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (316821022088237385601519915479294565041441 : Int) * (562868565553484595729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (178328594239995035941835825380592954944174662804233868016605489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P06AtanP2 * (q11EdgeS003G020082P06AtanDown ^ 2)) = N3.frac (178328594239995035941835825380592954944174662804233868016605489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178328594239995035941835825380592954944174662804233868016605489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (178328594239995035941835825380592954944174662804233868016605489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P06AtanP2 * (q11EdgeS003G020082P06AtanDown ^ 2)) = q11EdgeS003G020082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P06AtanDown ^ 2) 2 q11EdgeS003G020082P06AtanP2 q11EdgeS003G020082P06AtanP3 q11EdgeS003G020082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_87097b9f24fb9f49 : q11EdgeS003G020082P06AtanP4 = N3.frac (100375560037035401377549084968798761967403776791560018220672403673294117138047356481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanP4_exact : (q11EdgeS003G020082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G020082P06AtanP4 = N3.frac (100375560037035401377549084968798761967403776791560018220672403673294117138047356481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87097b9f24fb9f49
  have hBridge2 : q11EdgeS003G020082P06AtanP3 = N3.frac (178328594239995035941835825380592954944174662804233868016605489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ca58f1aab791546
  have hBridge3 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23724851223 : Int) * (-23724851223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P06AtanDown ^ 2) = (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) := pow_two q11EdgeS003G020082P06AtanDown
  have hBridge10 : (q11EdgeS003G020082P06AtanDown ^ 2) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178328594239995035941835825380592954944174662804233868016605489 : Int) * (562868565553484595729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (100375560037035401377549084968798761967403776791560018220672403673294117138047356481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P06AtanP3 * (q11EdgeS003G020082P06AtanDown ^ 2)) = N3.frac (100375560037035401377549084968798761967403776791560018220672403673294117138047356481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100375560037035401377549084968798761967403776791560018220672403673294117138047356481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (100375560037035401377549084968798761967403776791560018220672403673294117138047356481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P06AtanP3 * (q11EdgeS003G020082P06AtanDown ^ 2)) = q11EdgeS003G020082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P06AtanDown ^ 2) 3 q11EdgeS003G020082P06AtanP3 q11EdgeS003G020082P06AtanP4 q11EdgeS003G020082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e647c4d55ca837d : q11EdgeS003G020082P06AtanP5 = N3.frac (56498247494673789495750584072564833913178593964529871640428078574796527794094511462370031351343433069649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanP5_exact : (q11EdgeS003G020082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G020082P06AtanP5 = N3.frac (56498247494673789495750584072564833913178593964529871640428078574796527794094511462370031351343433069649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e647c4d55ca837d
  have hBridge2 : q11EdgeS003G020082P06AtanP4 = N3.frac (100375560037035401377549084968798761967403776791560018220672403673294117138047356481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87097b9f24fb9f49
  have hBridge3 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23724851223 : Int) * (-23724851223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P06AtanDown ^ 2) = (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) := pow_two q11EdgeS003G020082P06AtanDown
  have hBridge10 : (q11EdgeS003G020082P06AtanDown ^ 2) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (100375560037035401377549084968798761967403776791560018220672403673294117138047356481 : Int) * (562868565553484595729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (56498247494673789495750584072564833913178593964529871640428078574796527794094511462370031351343433069649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P06AtanP4 * (q11EdgeS003G020082P06AtanDown ^ 2)) = N3.frac (56498247494673789495750584072564833913178593964529871640428078574796527794094511462370031351343433069649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56498247494673789495750584072564833913178593964529871640428078574796527794094511462370031351343433069649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (56498247494673789495750584072564833913178593964529871640428078574796527794094511462370031351343433069649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P06AtanP4 * (q11EdgeS003G020082P06AtanDown ^ 2)) = q11EdgeS003G020082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P06AtanDown ^ 2) 4 q11EdgeS003G020082P06AtanP4 q11EdgeS003G020082P06AtanP5 q11EdgeS003G020082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a2a946aa502e3d2c : q11EdgeS003G020082P06AtanP6 = N3.frac (31801087523612790710571714314624382722993343272110272915716403943549563888916095815747583876103322392790253297278646264929121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanP6_exact : (q11EdgeS003G020082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G020082P06AtanP6 = N3.frac (31801087523612790710571714314624382722993343272110272915716403943549563888916095815747583876103322392790253297278646264929121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a2a946aa502e3d2c
  have hBridge2 : q11EdgeS003G020082P06AtanP5 = N3.frac (56498247494673789495750584072564833913178593964529871640428078574796527794094511462370031351343433069649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5e647c4d55ca837d
  have hBridge3 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-23724851223 : Int) * (-23724851223 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (562868565553484595729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P06AtanDown ^ 2) = (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanDown) := pow_two q11EdgeS003G020082P06AtanDown
  have hBridge10 : (q11EdgeS003G020082P06AtanDown ^ 2) = N3.frac (562868565553484595729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56498247494673789495750584072564833913178593964529871640428078574796527794094511462370031351343433069649 : Int) * (562868565553484595729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (31801087523612790710571714314624382722993343272110272915716403943549563888916095815747583876103322392790253297278646264929121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P06AtanP5 * (q11EdgeS003G020082P06AtanDown ^ 2)) = N3.frac (31801087523612790710571714314624382722993343272110272915716403943549563888916095815747583876103322392790253297278646264929121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31801087523612790710571714314624382722993343272110272915716403943549563888916095815747583876103322392790253297278646264929121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (31801087523612790710571714314624382722993343272110272915716403943549563888916095815747583876103322392790253297278646264929121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P06AtanP5 * (q11EdgeS003G020082P06AtanDown ^ 2)) = q11EdgeS003G020082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P06AtanDown ^ 2) 5 q11EdgeS003G020082P06AtanP5 q11EdgeS003G020082P06AtanP6 q11EdgeS003G020082P06AtanP5_exact hBridge19
def q11EdgeS003G020082P06AtanSeries : QI := ⟨((-370627901094160030483355190546067845646733731050613545418893129970519144807844667712014873409988289590378922644117043405107546040126695835938911270987182737463 : Rat) / (5005 * 2 ^ 520)), ((-370627901078535678988442702853927918993136457901294189087066903268899422367684702620665557883067035437138004657515765573511291984496714491138151613488023369673 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G020082P06AtanShifted : QI := ⟨((366010551913016589115666163190003504187875115848011092569279746934296441018859326035288786555290326980636574058227808489198637173137597929813396577375341445313694654084739961 : Rat) / (477313995361328125 * 2 ^ 520)), ((366010551914506643392062990885954358325017458095852138843871169051418801821908342482792158667547952817401322535029857923789703733324398222713153505574894092911191927682174087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G020082P06AtanPositive : QI := ⟨((2207475334581104126604933523321312136889363965674361923143660200578871993087502952251497391076883975125562769242509374788457986873312501266965043380937877478587132487000716153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2207475334582594180889522011013523086056214315138514036296673769416217123526233905347661338014644299035922901125356999376319147360528520637565366493643508322300584400890563719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G020082P06AtanValue : QI := ⟨((740736553857 : Rat) / 549755813888), ((370368276929 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_7fd3692818a2babb : q11EdgeS003G020082P06AtanSeries.lo = N3.frac (-370627901094160030483355190546067845646733731050613545418893129970519144807844667712014873409988289590378922644117043405107546040126695835938911270987182737463) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1db8df332698b4d : q11EdgeS003G020082P06AtanSeries.hi = N3.frac (-370627901078535678988442702853927918993136457901294189087066903268899422367684702620665557883067035437138004657515765573511291984496714491138151613488023369673) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanSeries_exact : atser q11EdgeS003G020082P06AtanRatio = q11EdgeS003G020082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082P06AtanRatio q11EdgeS003G020082P06AtanDown q11EdgeS003G020082P06AtanUp q11EdgeS003G020082P06AtanH0 q11EdgeS003G020082P06AtanP6 q11EdgeS003G020082P06AtanSeries
    q11EdgeS003G020082P06AtanDown_exact q11EdgeS003G020082P06AtanUp_exact q11EdgeS003G020082P06AtanH0_exact q11EdgeS003G020082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P06AtanDown = N3.frac (-23724851223) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082P06AtanUp = N3.frac (-11862425611) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G020082P06AtanH0 = N3.frac (994011953557019167090287648956082443213516711559752790492297420757514084761605802485462797837280506917729005555753262766317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21a4d1d70c07a748
  have hBridge7 : q11EdgeS003G020082P06AtanP6 = N3.frac (31801087523612790710571714314624382722993343272110272915716403943549563888916095815747583876103322392790253297278646264929121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a2a946aa502e3d2c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-23724851223 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23724851222 rfl
  have hBridge11 : q11EdgeS003G020082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-23724851223 : Int) * (994011953557019167090287648956082443213516711559752790492297420757514084761605802485462797837280506917729005555753262766317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-23582785712023865386576452279757507226163030004379339229088845234938653620296109086541128498990806189541142957841986590827696240655691 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanH0) = N3.frac (-23582785712023865386576452279757507226163030004379339229088845234938653620296109086541128498990806189541142957841986590827696240655691) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G020082P06AtanDown) = N3.frac (23724851223) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-23724851223) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (23724851223 : Int) * (31801087523612790710571714314624382722993343272110272915716403943549563888916095815747583876103322392790253297278646264929121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (754476070227314959068150375386522893231228690350184230175298102021283893791067671958624247982264988744953127322421073410288038365164983 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G020082P06AtanDown) * q11EdgeS003G020082P06AtanP6) = N3.frac (754476070227314959068150375386522893231228690350184230175298102021283893791067671958624247982264988744953127322421073410288038365164983) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (754476070227314959068150375386522893231228690350184230175298102021283893791067671958624247982264988744953127322421073410288038365164983 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (754476070227314959068150375386522893231228690350184230175298102021283893791067671958624247982264988744953127322421073410288038365164983 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G020082P06AtanDown) * q11EdgeS003G020082P06AtanP6) / (13 : Rat)) = N3.frac (754476070227314959068150375386522893231228690350184230175298102021283893791067671958624247982264988744953127322421073410288038365164983) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-23582785712023865386576452279757507226163030004379339229088845234938653620296109086541128498990806189541142957841986590827696240655691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (754476070227314959068150375386522893231228690350184230175298102021283893791067671958624247982264988744953127322421073410288038365164983 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-370627901094160030483355190546067845646733731050613545418893129970519144807844667712014873409988289590378922644117043405107546040126695835938911270987182737463 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanH0) - (((-q11EdgeS003G020082P06AtanDown) * q11EdgeS003G020082P06AtanP6) / (13 : Rat))) = N3.frac (-370627901094160030483355190546067845646733731050613545418893129970519144807844667712014873409988289590378922644117043405107546040126695835938911270987182737463) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-23582785712023865386576452279757507226163030004379339229088845234938653620296109086541128498990806189541142957841986590827696240655691 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (754476070227314959068150375386522893231228690350184230175298102021283893791067671958624247982264988744953127322421073410288038365164983 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-370627901094160030482774243971992813128251255261565922791105083878949502950609688173458484811769167482970781973170699363773932132088431609412989481446005700553 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanH0) + (((-q11EdgeS003G020082P06AtanDown) * q11EdgeS003G020082P06AtanP6) / (13 : Rat))) = N3.frac (-370627901094160030482774243971992813128251255261565922791105083878949502950609688173458484811769167482970781973170699363773932132088431609412989481446005700553) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-11862425611 : Int) * 1099511627776 - (-23724851223 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G020082P06AtanUp - q11EdgeS003G020082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-370627901094160030482774243971992813128251255261565922791105083878949502950609688173458484811769167482970781973170699363773932132088431609412989481446005700553 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-370627901078535678988442702853927918993136457901294189087066903268899422367684702620665557883067035437138004657515765573511291984496714491138151613488023369673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanH0) + (((-q11EdgeS003G020082P06AtanDown) * q11EdgeS003G020082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P06AtanUp - q11EdgeS003G020082P06AtanDown)) = N3.frac (-370627901078535678988442702853927918993136457901294189087066903268899422367684702620665557883067035437138004657515765573511291984496714491138151613488023369673) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G020082P06AtanSeries.lo = N3.frac (-370627901094160030483355190546067845646733731050613545418893129970519144807844667712014873409988289590378922644117043405107546040126695835938911270987182737463) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fd3692818a2babb
  have hBridge53 : q11EdgeS003G020082P06AtanSeries.hi = N3.frac (-370627901078535678988442702853927918993136457901294189087066903268899422367684702620665557883067035437138004657515765573511291984496714491138151613488023369673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1db8df332698b4d
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-370627901094160030483355190546067845646733731050613545418893129970519144807844667712014873409988289590378922644117043405107546040126695835938911270987182737463 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-370627901094160030483355190546067845646733731050613545418893129970519144807844667712014873409988289590378922644117043405107546040126695835938911270987182737463 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanH0) - (((-q11EdgeS003G020082P06AtanDown) * q11EdgeS003G020082P06AtanP6) / (13 : Rat))) = q11EdgeS003G020082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-370627901078535678988442702853927918993136457901294189087066903268899422367684702620665557883067035437138004657515765573511291984496714491138151613488023369673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-370627901078535678988442702853927918993136457901294189087066903268899422367684702620665557883067035437138004657515765573511291984496714491138151613488023369673 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G020082P06AtanDown * q11EdgeS003G020082P06AtanH0) + (((-q11EdgeS003G020082P06AtanDown) * q11EdgeS003G020082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P06AtanUp - q11EdgeS003G020082P06AtanDown)) = q11EdgeS003G020082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_75563ed6ebffb0c8 : q11EdgeS003G020082P06AtanShifted.lo = N3.frac (366010551913016589115666163190003504187875115848011092569279746934296441018859326035288786555290326980636574058227808489198637173137597929813396577375341445313694654084739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1efcdbf5b4db2e64 : q11EdgeS003G020082P06AtanShifted.hi = N3.frac (366010551914506643392062990885954358325017458095852138843871169051418801821908342482792158667547952817401322535029857923789703733324398222713153505574894092911191927682174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanShifted_exact : atanS q11EdgeS003G020082P06AtanReduced = q11EdgeS003G020082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082P06AtanReduced q11EdgeS003G020082P06AtanRatio q11EdgeS003G020082P06AtanIndex q11EdgeS003G020082P06AtanSeries q11EdgeS003G020082P06AtanShifted
    q11EdgeS003G020082P06AtanIndex_exact q11EdgeS003G020082P06AtanRatio_exact q11EdgeS003G020082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G020082P06AtanSeries.lo = N3.frac (-370627901094160030483355190546067845646733731050613545418893129970519144807844667712014873409988289590378922644117043405107546040126695835938911270987182737463) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7fd3692818a2babb
  have hBridge9 : q11EdgeS003G020082P06AtanSeries.hi = N3.frac (-370627901078535678988442702853927918993136457901294189087066903268899422367684702620665557883067035437138004657515765573511291984496714491138151613488023369673) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c1db8df332698b4d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-370627901094160030483355190546067845646733731050613545418893129970519144807844667712014873409988289590378922644117043405107546040126695835938911270987182737463 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (366010551913016589115666163190003504187875115848011092569279746934296441018859326035288786555290326980636574058227808489198637173137597929813396577375341445313694654084739961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G020082P06AtanSeries.lo) = N3.frac (366010551913016589115666163190003504187875115848011092569279746934296441018859326035288786555290326980636574058227808489198637173137597929813396577375341445313694654084739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-370627901078535678988442702853927918993136457901294189087066903268899422367684702620665557883067035437138004657515765573511291984496714491138151613488023369673 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (366010551914506643392062990885954358325017458095852138843871169051418801821908342482792158667547952817401322535029857923789703733324398222713153505574894092911191927682174087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G020082P06AtanSeries.hi) = N3.frac (366010551914506643392062990885954358325017458095852138843871169051418801821908342482792158667547952817401322535029857923789703733324398222713153505574894092911191927682174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G020082P06AtanShifted.lo = N3.frac (366010551913016589115666163190003504187875115848011092569279746934296441018859326035288786555290326980636574058227808489198637173137597929813396577375341445313694654084739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75563ed6ebffb0c8
  have hBridge21 : q11EdgeS003G020082P06AtanShifted.hi = N3.frac (366010551914506643392062990885954358325017458095852138843871169051418801821908342482792158667547952817401322535029857923789703733324398222713153505574894092911191927682174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1efcdbf5b4db2e64
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (366010551913016589115666163190003504187875115848011092569279746934296441018859326035288786555290326980636574058227808489198637173137597929813396577375341445313694654084739961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (366010551913016589115666163190003504187875115848011092569279746934296441018859326035288786555290326980636574058227808489198637173137597929813396577375341445313694654084739961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G020082P06AtanSeries.lo) = q11EdgeS003G020082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (366010551914506643392062990885954358325017458095852138843871169051418801821908342482792158667547952817401322535029857923789703733324398222713153505574894092911191927682174087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (366010551914506643392062990885954358325017458095852138843871169051418801821908342482792158667547952817401322535029857923789703733324398222713153505574894092911191927682174087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G020082P06AtanSeries.hi) = q11EdgeS003G020082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G020082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f428b04810bdc9a7 : q11EdgeS003G020082P06AtanPositive.lo = N3.frac (2207475334581104126604933523321312136889363965674361923143660200578871993087502952251497391076883975125562769242509374788457986873312501266965043380937877478587132487000716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53973fb8079988b0 : q11EdgeS003G020082P06AtanPositive.hi = N3.frac (2207475334582594180889522011013523086056214315138514036296673769416217123526233905347661338014644299035922901125356999376319147360528520637565366493643508322300584400890563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P06AtanPositive_exact : atanP q11EdgeS003G020082P06AtanMagnitude = q11EdgeS003G020082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082P06AtanMagnitude q11EdgeS003G020082P06AtanReduced q11EdgeS003G020082P06AtanShifted q11EdgeS003G020082P06AtanPositive
    q11EdgeS003G020082P06AtanReduced_exact q11EdgeS003G020082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P06AtanMagnitude = N3.frac (1730865405757563341769) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (1 : Int) * 393247049725000000000 < (1730865405757563341769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1337618356032563341768 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082P06AtanShifted.lo = N3.frac (366010551913016589115666163190003504187875115848011092569279746934296441018859326035288786555290326980636574058227808489198637173137597929813396577375341445313694654084739961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75563ed6ebffb0c8
  have hBridge24 : q11EdgeS003G020082P06AtanShifted.hi = N3.frac (366010551914506643392062990885954358325017458095852138843871169051418801821908342482792158667547952817401322535029857923789703733324398222713153505574894092911191927682174087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1efcdbf5b4db2e64
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (366010551914506643392062990885954358325017458095852138843871169051418801821908342482792158667547952817401322535029857923789703733324398222713153505574894092911191927682174087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2207475334581104126604933523321312136889363965674361923143660200578871993087502952251497391076883975125562769242509374788457986873312501266965043380937877478587132487000716153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P06AtanShifted.hi) = N3.frac (2207475334581104126604933523321312136889363965674361923143660200578871993087502952251497391076883975125562769242509374788457986873312501266965043380937877478587132487000716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (366010551913016589115666163190003504187875115848011092569279746934296441018859326035288786555290326980636574058227808489198637173137597929813396577375341445313694654084739961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2207475334582594180889522011013523086056214315138514036296673769416217123526233905347661338014644299035922901125356999376319147360528520637565366493643508322300584400890563719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P06AtanShifted.lo) = N3.frac (2207475334582594180889522011013523086056214315138514036296673769416217123526233905347661338014644299035922901125356999376319147360528520637565366493643508322300584400890563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082P06AtanPositive.lo = N3.frac (2207475334581104126604933523321312136889363965674361923143660200578871993087502952251497391076883975125562769242509374788457986873312501266965043380937877478587132487000716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f428b04810bdc9a7
  have hBridge46 : q11EdgeS003G020082P06AtanPositive.hi = N3.frac (2207475334582594180889522011013523086056214315138514036296673769416217123526233905347661338014644299035922901125356999376319147360528520637565366493643508322300584400890563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53973fb8079988b0
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2207475334581104126604933523321312136889363965674361923143660200578871993087502952251497391076883975125562769242509374788457986873312501266965043380937877478587132487000716153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2207475334581104126604933523321312136889363965674361923143660200578871993087502952251497391076883975125562769242509374788457986873312501266965043380937877478587132487000716153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P06AtanShifted.hi) = q11EdgeS003G020082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2207475334582594180889522011013523086056214315138514036296673769416217123526233905347661338014644299035922901125356999376319147360528520637565366493643508322300584400890563719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2207475334582594180889522011013523086056214315138514036296673769416217123526233905347661338014644299035922901125356999376319147360528520637565366493643508322300584400890563719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P06AtanShifted.lo) = q11EdgeS003G020082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082P06AtanValue_exact : atanI q11EdgeS003G020082P06AtanArgument = q11EdgeS003G020082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082P06AtanArgument q11EdgeS003G020082P06AtanMagnitude q11EdgeS003G020082P06AtanPositive q11EdgeS003G020082P06AtanValue
    q11EdgeS003G020082P06AtanMagnitude_exact q11EdgeS003G020082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P06AtanArgument = N3.frac (1730865405757563341769) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (0 : Int) * 393247049725000000000 ≤ (1730865405757563341769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1730865405757563341769 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P06AtanPositive.lo = N3.frac (2207475334581104126604933523321312136889363965674361923143660200578871993087502952251497391076883975125562769242509374788457986873312501266965043380937877478587132487000716153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f428b04810bdc9a7
  have hBridge10 : q11EdgeS003G020082P06AtanPositive.hi = N3.frac (2207475334582594180889522011013523086056214315138514036296673769416217123526233905347661338014644299035922901125356999376319147360528520637565366493643508322300584400890563719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53973fb8079988b0
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1481473107714 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2207475334581104126604933523321312136889363965674361923143660200578871993087502952251497391076883975125562769242509374788457986873312501266965043380937877478587132487000716153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1460701113443925751627869642019369037596463154232780124051814136154715557010752604825045489479430459362643023878572304552032696731100132693311985187533393430328577462766665728 rfl
  have hInt13 : (2207475334581104126604933523321312136889363965674361923143660200578871993087502952251497391076883975125562769242509374788457986873312501266965043380937877478587132487000716153 : Int) * 1099511627776 < ((1481473107714 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 177630885808093254313731801242844338087966189811773803084573193577399408089787009894031191729684571291375761527271510988080540170115506529878942870949294569671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G020082P06AtanPositive.lo) = N3.frac (1481473107714) 1099511627776 := root129_rdn_cert (1481473107714 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1481473107716 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2207475334582594180889522011013523086056214315138514036296673769416217123526233905347661338014644299035922901125356999376319147360528520637565366493643508322300584400890563719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1460701126114397998459270593570774420236373102728315029079798953418715866389341349007713110699397545592451683246914186599178156541792757432644333621380475779257458715938258943 rfl
  have hInt17 : (2207475334582594180889522011013523086056214315138514036296673769416217123526233905347661338014644299035922901125356999376319147360528520637565366493643508322300584400890563719 : Int) * 1099511627776 ≤ (1481473107716 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 177630873137621007482330849691438955448056241316238898056588376313399098711198265711363570509717485061567102158929628940935080359422881790546594437102212220742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G020082P06AtanPositive.hi) = N3.frac (1481473107716) 1099511627776 := root129_rup_cert (1481473107716 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082P06AtanValue.lo = N3.frac (740736553857) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G020082P06AtanValue.hi = N3.frac (370368276929) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1481473107714 : Int) * 549755813888 = (740736553857 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082P06AtanPositive.lo) = q11EdgeS003G020082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1481473107716 : Int) * 274877906944 = (370368276929 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082P06AtanPositive.hi) = q11EdgeS003G020082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082P06 : EV := ⟨⟨((-16900855873 : Rat) / 34359738368), ((-540827387933 : Rat) / 1099511627776)⟩, ⟨((364978529627 : Rat) / 1099511627776), ((91244632407 : Rat) / 274877906944)⟩, ⟨((740736553857 : Rat) / 549755813888), ((370368276929 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G020082P06AtU_exact : edge q11EdgeS003G020082P06U q11EdgeS003G020082Y = q11EdgeS003G020082P06 := by
  refine q11Edge082_exact q11EdgeS003G020082P06U q11EdgeS003G020082Y q11EdgeS003G020082P06LogArgument q11EdgeS003G020082P06AtanArgument q11EdgeS003G020082P06LogValue q11EdgeS003G020082P06AtanValue q11EdgeS003G020082P06
    q11EdgeS003G020082P06LogArgument_exact q11EdgeS003G020082P06AtanArgument_exact q11EdgeS003G020082P06LogValue_exact q11EdgeS003G020082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P06U = N3.frac (1730865405757563341769) (1273591196524462405000) := rfl
  have hBridge5 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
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
  have hInt17 : 0 < (1273591196524462405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1273591196524462404999 rfl
  have hInt18 : (0 : Int) * 1273591196524462405000 ≤ (1730865405757563341769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1730865405757563341769 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082P06LogValue.lo = N3.frac (364978529627) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G020082P06LogValue.hi = N3.frac (91244632407) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (364978529627 : Int) * (1099511627776 : Int) = (364978529627 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.lo) = N3.frac (364978529627) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (91244632407 : Int) * (274877906944 : Int) = (91244632407 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.hi) = N3.frac (91244632407) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082P06AtanValue.lo = N3.frac (740736553857) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G020082P06AtanValue.hi = N3.frac (370368276929) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((364978529627 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-734533098149 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.lo) - (1 : Rat)) = N3.frac (-734533098149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1730865405757563341769 : Int) * (-734533098149 : Int) * (1400328329611795172724865761280000 : Int) = (-1271377928970028983818693308285581 : Int) * 1273591196524462405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.lo) - (1 : Rat))) = N3.frac (-1271377928970028983818693308285581) (1400328329611795172724865761280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (740736553857 : Int) * (2188013015018429957382602752 : Int) = (910288951336652561060390625 : Int) * 254718239304892481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082P06AtanValue.lo) = N3.frac (910288951336652561060390625) (2188013015018429957382602752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2188013015018429957382602752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1400328329611795172724865761280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1271377928970028983818693308285581 : Int) * 2188013015018429957382602752 + (910288951336652561060390625 : Int) * 1400328329611795172724865761280000) * (1400328329611795172724865761280000 : Int) = (-688793000114571344740043308285581 : Int) * 1400328329611795172724865761280000 * 2188013015018429957382602752 := rfl
  have hBridge57 : ((q11EdgeS003G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P06AtanValue.lo)) = N3.frac (-688793000114571344740043308285581) (1400328329611795172724865761280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((91244632407 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-183633274537 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.hi) - (1 : Rat)) = N3.frac (-183633274537) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (350082082402948793181216440320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1730865405757563341769 : Int) * (-183633274537 : Int) * (350082082402948793181216440320000 : Int) = (-317844482242074529603233936235953 : Int) * 1273591196524462405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.hi) - (1 : Rat))) = N3.frac (-317844482242074529603233936235953) (350082082402948793181216440320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1094006507509214978691301376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (370368276929 : Int) * (1094006507509214978691301376 : Int) = (455144475668940729045390625 : Int) * 254718239304892481 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082P06AtanValue.hi) = N3.frac (455144475668940729045390625) (1094006507509214978691301376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (350082082402948793181216440320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1094006507509214978691301376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (350082082402948793181216440320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-317844482242074529603233936235953 : Int) * 1094006507509214978691301376 + (455144475668940729045390625 : Int) * 350082082402948793181216440320000) * (350082082402948793181216440320000 : Int) = (-172198250028013496308708936235953 : Int) * 350082082402948793181216440320000 * 1094006507509214978691301376 := rfl
  have hBridge77 : ((q11EdgeS003G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P06AtanValue.hi)) = N3.frac (-172198250028013496308708936235953) (350082082402948793181216440320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1400328329611795172724865761280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-540827387936 : Int) * 1400328329611795172724865761280000 ≤ (-688793000114571344740043308285581 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42330409032827807487174738182144 rfl
  have hInt80 : (-688793000114571344740043308285581 : Int) * 1099511627776 < ((-540827387936 : Int)+1) * 1400328329611795172724865761280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1357997920578967365237691023097855 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P06AtanValue.lo))) = N3.frac (-540827387936) 1099511627776 := root129_rdn_cert (-540827387936 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (350082082402948793181216440320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-540827387933 : Int)-1) * 350082082402948793181216440320000 < (-172198250028013496308708936235953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2384949269347845173125654249471 rfl
  have hInt84 : (-172198250028013496308708936235953 : Int) * 1099511627776 ≤ (-540827387933 : Int) * 350082082402948793181216440320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 347697133133600948008090786070528 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P06AtanValue.hi))) = N3.frac (-540827387933) 1099511627776 := root129_rup_cert (-540827387933 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082P06.g.lo = N3.frac (-16900855873) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-540827387936 : Int) * 34359738368 = (-16900855873 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P06AtanValue.lo))) = q11EdgeS003G020082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082P06.g.hi = N3.frac (-540827387933) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-540827387933 : Int) * 1099511627776 = (-540827387933 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P06AtanValue.hi))) = q11EdgeS003G020082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082P06.l.lo = N3.frac (364978529627) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (364978529627 : Int) * 1099511627776 = (364978529627 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.lo) = q11EdgeS003G020082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082P06.l.hi = N3.frac (91244632407) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (91244632407 : Int) * 274877906944 = (91244632407 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P06LogValue.hi) = q11EdgeS003G020082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082P06.a.lo = N3.frac (740736553857) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (740736553857 : Int) * 549755813888 = (740736553857 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G020082P06AtanValue.lo = q11EdgeS003G020082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082P06.a.hi = N3.frac (370368276929) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (370368276929 : Int) * 274877906944 = (370368276929 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G020082P06AtanValue.hi = q11EdgeS003G020082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082P06_exact : edge (q11EdgeS003G020082X - pinnedEdge 6) q11EdgeS003G020082Y = q11EdgeS003G020082P06 := by
  rw [q11EdgeS003G020082P06U_exact]
  exact q11EdgeS003G020082P06AtU_exact

end Li2Lean.P0.Q11Data
end
