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
def q11EdgeS003G020082P08U : Rat := ((1412467606626447740519 : Rat) / 1273591196524462405000)
def q11EdgeS003G020082P08LogArgument : Rat := ((2149707981886462139638024026629360354389361 : Rat) / 1622034535864611819557033574258384025000000)
def q11EdgeS003G020082P08AtanArgument : Rat := ((1412467606626447740519 : Rat) / 393247049725000000000)
theorem q11EdgeS003G020082P08U_exact : q11EdgeS003G020082X - pinnedEdge 8 = q11EdgeS003G020082P08U := by
  have hBridge1 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004456602282025746769 : Int) * 32 - (40 : Int) * 1273591196524462405000) * (1273591196524462405000 : Int) = (1412467606626447740519 : Int) * 1273591196524462405000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G020082X - pinnedEdge 8) = N3.frac (1412467606626447740519) (1273591196524462405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082P08U = N3.frac (1412467606626447740519) (1273591196524462405000) := rfl
  have hInt9 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1412467606626447740519 : Int) * 1273591196524462405000 = (1412467606626447740519 : Int) * 1273591196524462405000 := rfl
  have hBridge12 : (q11EdgeS003G020082X - pinnedEdge 8) = q11EdgeS003G020082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G020082P08LogArgument_exact : q11EdgeS003G020082P08U ^ 2 + q11EdgeS003G020082Y ^ 2 = q11EdgeS003G020082P08LogArgument := by
  have hBridge1 : q11EdgeS003G020082P08U = N3.frac (1412467606626447740519) (1273591196524462405000) := rfl
  have hInt2 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1412467606626447740519 : Int) * (1412467606626447740519 : Int) * (1622034535864611819557033574258384025000000 : Int) = (1995064739769045517062399026629360354389361 : Int) * 1273591196524462405000 * 1273591196524462405000 := rfl
  have hBridge6 : (q11EdgeS003G020082P08U * q11EdgeS003G020082P08U) = N3.frac (1995064739769045517062399026629360354389361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08U ^ 2) = (q11EdgeS003G020082P08U * q11EdgeS003G020082P08U) := pow_two q11EdgeS003G020082P08U
  have hBridge8 : (q11EdgeS003G020082P08U ^ 2) = N3.frac (1995064739769045517062399026629360354389361) (1622034535864611819557033574258384025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1995064739769045517062399026629360354389361 : Int) * 64881381434584472782281342970335361 + (6185729684696664903025000000000000 : Int) * 1622034535864611819557033574258384025000000) * (1622034535864611819557033574258384025000000 : Int) = (2149707981886462139638024026629360354389361 : Int) * 1622034535864611819557033574258384025000000 * 64881381434584472782281342970335361 := rfl
  have hBridge21 : ((q11EdgeS003G020082P08U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = N3.frac (2149707981886462139638024026629360354389361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G020082P08LogArgument = N3.frac (2149707981886462139638024026629360354389361) (1622034535864611819557033574258384025000000) := rfl
  have hInt23 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2149707981886462139638024026629360354389361 : Int) * 1622034535864611819557033574258384025000000 = (2149707981886462139638024026629360354389361 : Int) * 1622034535864611819557033574258384025000000 := rfl
  have hBridge26 : ((q11EdgeS003G020082P08U ^ 2) + (q11EdgeS003G020082Y ^ 2)) = q11EdgeS003G020082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G020082P08AtanArgument_exact : q11EdgeS003G020082P08U / q11EdgeS003G020082Y = q11EdgeS003G020082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G020082P08U = N3.frac (1412467606626447740519) (1273591196524462405000) := rfl
  have hBridge2 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := rfl
  have hInt3 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (78649409945000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1412467606626447740519 : Int) * 254718239304892481 * (393247049725000000000 : Int) = (1412467606626447740519 : Int) * 1273591196524462405000 * (78649409945000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G020082P08U / q11EdgeS003G020082Y) = N3.frac (1412467606626447740519) (393247049725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G020082P08AtanArgument = N3.frac (1412467606626447740519) (393247049725000000000) := rfl
  have hInt10 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1412467606626447740519 : Int) * 393247049725000000000 = (1412467606626447740519 : Int) * 393247049725000000000 := rfl
  have hBridge13 : (q11EdgeS003G020082P08U / q11EdgeS003G020082Y) = q11EdgeS003G020082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G020082P08LogK : Int := 0
def q11EdgeS003G020082P08LogDown : Rat := ((1457200121295 : Rat) / 1099511627776)
def q11EdgeS003G020082P08LogUp : Rat := ((91075007581 : Rat) / 68719476736)
def q11EdgeS003G020082P08LogY : Rat := ((357688493519 : Rat) / 2556711749071)
theorem q11EdgeS003G020082P08LogK_exact : logRed q11EdgeS003G020082P08LogArgument = q11EdgeS003G020082P08LogK := by
  have hBridge1 : q11EdgeS003G020082P08LogArgument = N3.frac (2149707981886462139638024026629360354389361) (1622034535864611819557033574258384025000000) := rfl
  have hInt2 : (1622034535864611819557033574258384025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-28497827570084063972886791837883102475759 : Int) * 2149707981886462139638024026629360354389361 + (37768620851946656221644612816040853681670 : Int) * 1622034535864611819557033574258384025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G020082P08LogArgument.num = (2149707981886462139638024026629360354389361 : Int) ∧ q11EdgeS003G020082P08LogArgument.den = (1622034535864611819557033574258384025000000 : Nat) := N3.canonical hInt2 (-28497827570084063972886791837883102475759) (37768620851946656221644612816040853681670) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2149707981886462139638024026629360354389361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2149707981886462139638024026629360354389361 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2149707981886462139638024026629360354389361 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1622034535864611819557033574258384025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1622034535864611819557033574258384025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1622034535864611819557033574258384025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2149707981886462139638024026629360354389361 : Int) * 1 * (1622034535864611819557033574258384025000000 : Int) = (2149707981886462139638024026629360354389361 : Int) * 1622034535864611819557033574258384025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G020082P08LogArgument / pow2z (0 : Int)) = N3.frac (2149707981886462139638024026629360354389361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (2149707981886462139638024026629360354389361 : Int) * 3 ≤ (4 : Int) * 1622034535864611819557033574258384025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39014197799060859314062217145455036831917 rfl
  have hBridge42 : (q11EdgeS003G020082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt45 : (2 : Int) * 1622034535864611819557033574258384025000000 ≤ (2149707981886462139638024026629360354389361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3205054873930162779800004931371313013168083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G020082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G020082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G020082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2149707981886462139638024026629360354389361 : Int) - (Nat.log2 1622034535864611819557033574258384025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G020082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G020082P08LogDown_exact : rdn (q11EdgeS003G020082P08LogArgument / pow2z q11EdgeS003G020082P08LogK) = q11EdgeS003G020082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G020082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P08LogArgument = N3.frac (2149707981886462139638024026629360354389361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2149707981886462139638024026629360354389361 : Int) * 1 * (1622034535864611819557033574258384025000000 : Int) = (2149707981886462139638024026629360354389361 : Int) * 1622034535864611819557033574258384025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P08LogArgument / pow2z q11EdgeS003G020082P08LogK) = N3.frac (2149707981886462139638024026629360354389361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1622034535864611819557033574258384025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1457200121295 : Int) * 1622034535864611819557033574258384025000000 ≤ (2149707981886462139638024026629360354389361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 452539214599631363741382987636227231491136 rfl
  have hInt18 : (2149707981886462139638024026629360354389361 : Int) * 1099511627776 < ((1457200121295 : Int)+1) * 1622034535864611819557033574258384025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1169495321264980455815650586622156793508863 rfl
  have hBridge19 : (rdn (q11EdgeS003G020082P08LogArgument / pow2z q11EdgeS003G020082P08LogK)) = N3.frac (1457200121295) 1099511627776 := root129_rdn_cert (1457200121295 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P08LogDown = N3.frac (1457200121295) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1457200121295 : Int) * 1099511627776 = (1457200121295 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G020082P08LogArgument / pow2z q11EdgeS003G020082P08LogK)) = q11EdgeS003G020082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P08LogUp_exact : rup (q11EdgeS003G020082P08LogArgument / pow2z q11EdgeS003G020082P08LogK) = q11EdgeS003G020082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G020082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G020082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G020082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P08LogArgument = N3.frac (2149707981886462139638024026629360354389361) (1622034535864611819557033574258384025000000) := rfl
  have hInt10 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1622034535864611819557033574258384025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2149707981886462139638024026629360354389361 : Int) * 1 * (1622034535864611819557033574258384025000000 : Int) = (2149707981886462139638024026629360354389361 : Int) * 1622034535864611819557033574258384025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P08LogArgument / pow2z q11EdgeS003G020082P08LogK) = N3.frac (2149707981886462139638024026629360354389361) (1622034535864611819557033574258384025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1622034535864611819557033574258384025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1457200121296 : Int)-1) * 1622034535864611819557033574258384025000000 < (2149707981886462139638024026629360354389361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 452539214599631363741382987636227231491135 rfl
  have hInt18 : (2149707981886462139638024026629360354389361 : Int) * 1099511627776 ≤ (1457200121296 : Int) * 1622034535864611819557033574258384025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1169495321264980455815650586622156793508864 rfl
  have hBridge19 : (rup (q11EdgeS003G020082P08LogArgument / pow2z q11EdgeS003G020082P08LogK)) = N3.frac (1457200121296) 1099511627776 := root129_rup_cert (1457200121296 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G020082P08LogUp = N3.frac (91075007581) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1457200121296 : Int) * 68719476736 = (91075007581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G020082P08LogArgument / pow2z q11EdgeS003G020082P08LogK)) = q11EdgeS003G020082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G020082P08LogY_exact : logCoordinate q11EdgeS003G020082P08LogDown = q11EdgeS003G020082P08LogY := by
  have hBridge1 : q11EdgeS003G020082P08LogDown = N3.frac (1457200121295) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1457200121295 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (357688493519 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G020082P08LogDown - (1 : Rat)) = N3.frac (357688493519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1457200121295 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2556711749071 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G020082P08LogDown + (1 : Rat)) = N3.frac (2556711749071) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (357688493519 : Int) * 1099511627776 * (2556711749071 : Int) = (357688493519 : Int) * 1099511627776 * (2556711749071 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G020082P08LogDown - (1 : Rat)) / (q11EdgeS003G020082P08LogDown + (1 : Rat))) = N3.frac (357688493519) (2556711749071) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G020082P08LogDown = ((q11EdgeS003G020082P08LogDown - (1 : Rat)) / (q11EdgeS003G020082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G020082P08LogDown = N3.frac (357688493519) (2556711749071) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt23 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357688493519 : Int) * 2556711749071 = (357688493519 : Int) * 2556711749071 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G020082P08LogDown = q11EdgeS003G020082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G020082P08LogH0 : Rat := ((5946762646612262793610390143746532588598629640078825540910526226147956459676603754188549357082176766354238157843244147221306804 : Rat) / 5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495)
def q11EdgeS003G020082P08LogH1 : Rat := ((304845693481304180818671541936784375469235182022676245194527931038655153030482257215186162494391126469 : Rat) / 903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695)
def q11EdgeS003G020082P08LogH2 : Rat := ((28044515714681896019308856724060444129110052512506440560210580217910048872864 : Rat) / 138259761093575302195130908934469833994363663781257315859230634046080415570895)
def q11EdgeS003G020082P08LogH3 : Rat := ((4295641299550305846571324638840250711409197193590319 : Rat) / 29611492897243575910169818610829478330524991540002933)
def q11EdgeS003G020082P08LogH4 : Rat := ((73055994171777638108023700 : Rat) / 647140721815931514866941059)
def q11EdgeS003G020082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P08LogP1 : Rat := ((127941058395891705003361 : Rat) / 6536774967837692069363041)
def q11EdgeS003G020082P08LogP2 : Rat := ((16368914423460971339838041882344209041021296321 : Rat) / 42729426980149460187835236090663027893975456767681)
def q11EdgeS003G020082P08LogP3 : Rat := ((2094256236129374135084628493137298774217284024733142446417789881934881 : Rat) / 279312648673889499384102846332262290897704371275267304766122493022384677921)
def q11EdgeS003G020082P08LogP4 : Rat := ((267941359402588623755741611080116464343187887195581486460410572243781832697456929855288135041 : Rat) / 1825803930051924616765067947961840764416951833266729860502465631754087363155307763757880664406117761)
def q11EdgeS003G020082P08LogP5 : Rat := ((34280701110001198076882657877430773525683979602823977536821481357365587418101538843049674756163989166895358326872801 : Rat) / 11934869426143101317457334376510962001129620850031710178921163959637337265356803091179223935424606856442769084756398907071201)
def q11EdgeS003G020082P08LogP6 : Rat := ((4385909182566772874372916885821038025398551087713656279796205419367677270757832941128743149870415206477841607368416123565013805352324484161 : Rat) / 78015555709223625518863327606959287108547652183978112836671656336265136755023138598106810494398713514316613569222743581277849476178227911626904882241)
theorem q11EdgeS003G020082P08LogH6_exact : hsum (q11EdgeS003G020082P08LogY ^ 2) 6 0 = q11EdgeS003G020082P08LogH6 := by
  have hBridge1 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt2 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge6 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge8 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G020082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G020082P08LogH5_exact : hsum (q11EdgeS003G020082P08LogY ^ 2) 5 1 = q11EdgeS003G020082P08LogH5 := by
  have hBridge1 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt2 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge6 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge8 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127941058395891705003361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6536774967837692069363041 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH6)) = q11EdgeS003G020082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P08LogY ^ 2) 5 0 q11EdgeS003G020082P08LogH6 q11EdgeS003G020082P08LogH5 q11EdgeS003G020082P08LogH6_exact hBridge32
theorem q11EdgeS003G020082P08LogH4_exact : hsum (q11EdgeS003G020082P08LogY ^ 2) 4 2 = q11EdgeS003G020082P08LogH4 := by
  have hBridge1 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt2 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge6 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge8 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P08LogH4 = N3.frac (73055994171777638108023700) (647140721815931514866941059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71904524646214612762993451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127941058395891705003361 : Int) * (1 : Int) * (71904524646214612762993451 : Int) = (127941058395891705003361 : Int) * 6536774967837692069363041 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH5) = N3.frac (127941058395891705003361) (71904524646214612762993451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71904524646214612762993451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (647140721815931514866941059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71904524646214612762993451 + (127941058395891705003361 : Int) * 9) * (647140721815931514866941059 : Int) = (73055994171777638108023700 : Int) * 9 * 71904524646214612762993451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH5)) = N3.frac (73055994171777638108023700) (647140721815931514866941059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (647140721815931514866941059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (647140721815931514866941059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73055994171777638108023700 : Int) * 647140721815931514866941059 = (73055994171777638108023700 : Int) * 647140721815931514866941059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH5)) = q11EdgeS003G020082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P08LogY ^ 2) 4 1 q11EdgeS003G020082P08LogH5 q11EdgeS003G020082P08LogH4 q11EdgeS003G020082P08LogH5_exact hBridge32
theorem q11EdgeS003G020082P08LogH3_exact : hsum (q11EdgeS003G020082P08LogY ^ 2) 3 3 = q11EdgeS003G020082P08LogH3 := by
  have hBridge1 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt2 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge6 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge8 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P08LogH3 = N3.frac (4295641299550305846571324638840250711409197193590319) (29611492897243575910169818610829478330524991540002933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P08LogH4 = N3.frac (73055994171777638108023700) (647140721815931514866941059) := rfl
  have hInt19 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (647140721815931514866941059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4230213271034796558595688372975639761503570220000419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127941058395891705003361 : Int) * (73055994171777638108023700 : Int) * (4230213271034796558595688372975639761503570220000419 : Int) = (9346861216501326853662323694944421415089567655700 : Int) * 6536774967837692069363041 * 647140721815931514866941059 := rfl
  have hBridge23 : ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH4) = N3.frac (9346861216501326853662323694944421415089567655700) (4230213271034796558595688372975639761503570220000419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4230213271034796558595688372975639761503570220000419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29611492897243575910169818610829478330524991540002933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4230213271034796558595688372975639761503570220000419 + (9346861216501326853662323694944421415089567655700 : Int) * 7) * (29611492897243575910169818610829478330524991540002933 : Int) = (4295641299550305846571324638840250711409197193590319 : Int) * 7 * 4230213271034796558595688372975639761503570220000419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH4)) = N3.frac (4295641299550305846571324638840250711409197193590319) (29611492897243575910169818610829478330524991540002933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29611492897243575910169818610829478330524991540002933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29611492897243575910169818610829478330524991540002933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4295641299550305846571324638840250711409197193590319 : Int) * 29611492897243575910169818610829478330524991540002933 = (4295641299550305846571324638840250711409197193590319 : Int) * 29611492897243575910169818610829478330524991540002933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH4)) = q11EdgeS003G020082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P08LogY ^ 2) 3 2 q11EdgeS003G020082P08LogH4 q11EdgeS003G020082P08LogH3 q11EdgeS003G020082P08LogH4_exact hBridge32
theorem q11EdgeS003G020082P08LogH2_exact : hsum (q11EdgeS003G020082P08LogY ^ 2) 2 4 = q11EdgeS003G020082P08LogH2 := by
  have hBridge1 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt2 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge6 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge8 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P08LogH2 = N3.frac (28044515714681896019308856724060444129110052512506440560210580217910048872864) (138259761093575302195130908934469833994363663781257315859230634046080415570895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P08LogH3 = N3.frac (4295641299550305846571324638840250711409197193590319) (29611492897243575910169818610829478330524991540002933) := rfl
  have hInt19 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29611492897243575910169818610829478330524991540002933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27651952218715060439026181786893966798872732756251463171846126809216083114179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127941058395891705003361 : Int) * (4295641299550305846571324638840250711409197193590319 : Int) * (27651952218715060439026181786893966798872732756251463171846126809216083114179 : Int) = (78512699193367116056534987433295466047463951250995477672890681738793151737 : Int) * 6536774967837692069363041 * 29611492897243575910169818610829478330524991540002933 := rfl
  have hBridge23 : ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH3) = N3.frac (78512699193367116056534987433295466047463951250995477672890681738793151737) (27651952218715060439026181786893966798872732756251463171846126809216083114179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27651952218715060439026181786893966798872732756251463171846126809216083114179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (138259761093575302195130908934469833994363663781257315859230634046080415570895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27651952218715060439026181786893966798872732756251463171846126809216083114179 + (78512699193367116056534987433295466047463951250995477672890681738793151737 : Int) * 5) * (138259761093575302195130908934469833994363663781257315859230634046080415570895 : Int) = (28044515714681896019308856724060444129110052512506440560210580217910048872864 : Int) * 5 * 27651952218715060439026181786893966798872732756251463171846126809216083114179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH3)) = N3.frac (28044515714681896019308856724060444129110052512506440560210580217910048872864) (138259761093575302195130908934469833994363663781257315859230634046080415570895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (138259761093575302195130908934469833994363663781257315859230634046080415570895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (138259761093575302195130908934469833994363663781257315859230634046080415570895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28044515714681896019308856724060444129110052512506440560210580217910048872864 : Int) * 138259761093575302195130908934469833994363663781257315859230634046080415570895 = (28044515714681896019308856724060444129110052512506440560210580217910048872864 : Int) * 138259761093575302195130908934469833994363663781257315859230634046080415570895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH3)) = q11EdgeS003G020082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P08LogY ^ 2) 2 3 q11EdgeS003G020082P08LogH3 q11EdgeS003G020082P08LogH2 q11EdgeS003G020082P08LogH3_exact hBridge32
theorem q11EdgeS003G020082P08LogH1_exact : hsum (q11EdgeS003G020082P08LogY ^ 2) 1 5 = q11EdgeS003G020082P08LogH1 := by
  have hBridge1 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt2 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge6 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge8 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P08LogH1 = N3.frac (304845693481304180818671541936784375469235182022676245194527931038655153030482257215186162494391126469) (903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P08LogH2 = N3.frac (28044515714681896019308856724060444129110052512506440560210580217910048872864) (138259761093575302195130908934469833994363663781257315859230634046080415570895) := rfl
  have hInt19 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (138259761093575302195130908934469833994363663781257315859230634046080415570895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127941058395891705003361 : Int) * (28044515714681896019308856724060444129110052512506440560210580217910048872864 : Int) * (903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695 : Int) = (3588045022736619052435330523080649340438129533665818211621101799230738109856476195135852867381695904 : Int) * 6536774967837692069363041 * 138259761093575302195130908934469833994363663781257315859230634046080415570895 := rfl
  have hBridge23 : ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH2) = N3.frac (3588045022736619052435330523080649340438129533665818211621101799230738109856476195135852867381695904) (903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695 + (3588045022736619052435330523080649340438129533665818211621101799230738109856476195135852867381695904 : Int) * 3) * (903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695 : Int) = (304845693481304180818671541936784375469235182022676245194527931038655153030482257215186162494391126469 : Int) * 3 * 903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH2)) = N3.frac (304845693481304180818671541936784375469235182022676245194527931038655153030482257215186162494391126469) (903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304845693481304180818671541936784375469235182022676245194527931038655153030482257215186162494391126469 : Int) * 903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695 = (304845693481304180818671541936784375469235182022676245194527931038655153030482257215186162494391126469 : Int) * 903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH2)) = q11EdgeS003G020082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P08LogY ^ 2) 1 4 q11EdgeS003G020082P08LogH2 q11EdgeS003G020082P08LogH1 q11EdgeS003G020082P08LogH2_exact hBridge32
theorem q11EdgeS003G020082P08LogH0_exact : hsum (q11EdgeS003G020082P08LogY ^ 2) 0 6 = q11EdgeS003G020082P08LogH0 := by
  have hBridge1 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt2 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge6 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge8 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G020082P08LogH0 = N3.frac (5946762646612262793610390143746532588598629640078825540910526226147956459676603754188549357082176766354238157843244147221306804) (5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G020082P08LogH1 = N3.frac (304845693481304180818671541936784375469235182022676245194527931038655153030482257215186162494391126469) (903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695) := rfl
  have hInt19 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (127941058395891705003361 : Int) * (304845693481304180818671541936784375469235182022676245194527931038655153030482257215186162494391126469 : Int) * (5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495 : Int) = (39002280671427641469009627373606398039467319313129002344550066127474513324986224054833509046996372415067460888826688221062309 : Int) * 6536774967837692069363041 * 903772945375702685298708634241111178386391157467031280948720487718273244761877343060150928881028291695 := rfl
  have hBridge23 : ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH1) = N3.frac (39002280671427641469009627373606398039467319313129002344550066127474513324986224054833509046996372415067460888826688221062309) (5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495 + (39002280671427641469009627373606398039467319313129002344550066127474513324986224054833509046996372415067460888826688221062309 : Int) * 1) * (5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495 : Int) = (5946762646612262793610390143746532588598629640078825540910526226147956459676603754188549357082176766354238157843244147221306804 : Int) * 1 * 5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH1)) = N3.frac (5946762646612262793610390143746532588598629640078825540910526226147956459676603754188549357082176766354238157843244147221306804) (5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5946762646612262793610390143746532588598629640078825540910526226147956459676603754188549357082176766354238157843244147221306804 : Int) * 5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495 = (5946762646612262793610390143746532588598629640078825540910526226147956459676603754188549357082176766354238157843244147221306804 : Int) * 5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G020082P08LogY ^ 2) * q11EdgeS003G020082P08LogH1)) = q11EdgeS003G020082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G020082P08LogY ^ 2) 0 5 q11EdgeS003G020082P08LogH1 q11EdgeS003G020082P08LogH0 q11EdgeS003G020082P08LogH1_exact hBridge32
theorem q11EdgeS003G020082P08LogP0_exact : (q11EdgeS003G020082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P08LogP0 := by
  have hBridge1 : q11EdgeS003G020082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G020082P08LogP1_exact : (q11EdgeS003G020082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P08LogP1 := by
  have hBridge1 : q11EdgeS003G020082P08LogP1 = N3.frac (127941058395891705003361) (6536774967837692069363041) := rfl
  have hBridge2 : q11EdgeS003G020082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt4 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge8 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge10 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (127941058395891705003361 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 1 * 6536774967837692069363041 := rfl
  have hBridge15 : (q11EdgeS003G020082P08LogP0 * (q11EdgeS003G020082P08LogY ^ 2)) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (127941058395891705003361 : Int) * 6536774967837692069363041 = (127941058395891705003361 : Int) * 6536774967837692069363041 := rfl
  have hBridge19 : (q11EdgeS003G020082P08LogP0 * (q11EdgeS003G020082P08LogY ^ 2)) = q11EdgeS003G020082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P08LogY ^ 2) 0 q11EdgeS003G020082P08LogP0 q11EdgeS003G020082P08LogP1 q11EdgeS003G020082P08LogP0_exact hBridge19
theorem q11EdgeS003G020082P08LogP2_exact : (q11EdgeS003G020082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P08LogP2 := by
  have hBridge1 : q11EdgeS003G020082P08LogP2 = N3.frac (16368914423460971339838041882344209041021296321) (42729426980149460187835236090663027893975456767681) := rfl
  have hBridge2 : q11EdgeS003G020082P08LogP1 = N3.frac (127941058395891705003361) (6536774967837692069363041) := rfl
  have hBridge3 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt4 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge8 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge10 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge9.trans hBridge8
  have hInt11 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42729426980149460187835236090663027893975456767681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127941058395891705003361 : Int) * (127941058395891705003361 : Int) * (42729426980149460187835236090663027893975456767681 : Int) = (16368914423460971339838041882344209041021296321 : Int) * 6536774967837692069363041 * 6536774967837692069363041 := rfl
  have hBridge15 : (q11EdgeS003G020082P08LogP1 * (q11EdgeS003G020082P08LogY ^ 2)) = N3.frac (16368914423460971339838041882344209041021296321) (42729426980149460187835236090663027893975456767681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42729426980149460187835236090663027893975456767681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42729426980149460187835236090663027893975456767681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16368914423460971339838041882344209041021296321 : Int) * 42729426980149460187835236090663027893975456767681 = (16368914423460971339838041882344209041021296321 : Int) * 42729426980149460187835236090663027893975456767681 := rfl
  have hBridge19 : (q11EdgeS003G020082P08LogP1 * (q11EdgeS003G020082P08LogY ^ 2)) = q11EdgeS003G020082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P08LogY ^ 2) 1 q11EdgeS003G020082P08LogP1 q11EdgeS003G020082P08LogP2 q11EdgeS003G020082P08LogP1_exact hBridge19
theorem q11EdgeS003G020082P08LogP3_exact : (q11EdgeS003G020082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P08LogP3 := by
  have hBridge1 : q11EdgeS003G020082P08LogP3 = N3.frac (2094256236129374135084628493137298774217284024733142446417789881934881) (279312648673889499384102846332262290897704371275267304766122493022384677921) := rfl
  have hBridge2 : q11EdgeS003G020082P08LogP2 = N3.frac (16368914423460971339838041882344209041021296321) (42729426980149460187835236090663027893975456767681) := rfl
  have hBridge3 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt4 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge8 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge10 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge9.trans hBridge8
  have hInt11 : (42729426980149460187835236090663027893975456767681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (279312648673889499384102846332262290897704371275267304766122493022384677921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16368914423460971339838041882344209041021296321 : Int) * (127941058395891705003361 : Int) * (279312648673889499384102846332262290897704371275267304766122493022384677921 : Int) = (2094256236129374135084628493137298774217284024733142446417789881934881 : Int) * 42729426980149460187835236090663027893975456767681 * 6536774967837692069363041 := rfl
  have hBridge15 : (q11EdgeS003G020082P08LogP2 * (q11EdgeS003G020082P08LogY ^ 2)) = N3.frac (2094256236129374135084628493137298774217284024733142446417789881934881) (279312648673889499384102846332262290897704371275267304766122493022384677921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (279312648673889499384102846332262290897704371275267304766122493022384677921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (279312648673889499384102846332262290897704371275267304766122493022384677921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2094256236129374135084628493137298774217284024733142446417789881934881 : Int) * 279312648673889499384102846332262290897704371275267304766122493022384677921 = (2094256236129374135084628493137298774217284024733142446417789881934881 : Int) * 279312648673889499384102846332262290897704371275267304766122493022384677921 := rfl
  have hBridge19 : (q11EdgeS003G020082P08LogP2 * (q11EdgeS003G020082P08LogY ^ 2)) = q11EdgeS003G020082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P08LogY ^ 2) 2 q11EdgeS003G020082P08LogP2 q11EdgeS003G020082P08LogP3 q11EdgeS003G020082P08LogP2_exact hBridge19
theorem q11EdgeS003G020082P08LogP4_exact : (q11EdgeS003G020082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P08LogP4 := by
  have hBridge1 : q11EdgeS003G020082P08LogP4 = N3.frac (267941359402588623755741611080116464343187887195581486460410572243781832697456929855288135041) (1825803930051924616765067947961840764416951833266729860502465631754087363155307763757880664406117761) := rfl
  have hBridge2 : q11EdgeS003G020082P08LogP3 = N3.frac (2094256236129374135084628493137298774217284024733142446417789881934881) (279312648673889499384102846332262290897704371275267304766122493022384677921) := rfl
  have hBridge3 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt4 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge8 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge10 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge9.trans hBridge8
  have hInt11 : (279312648673889499384102846332262290897704371275267304766122493022384677921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1825803930051924616765067947961840764416951833266729860502465631754087363155307763757880664406117761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2094256236129374135084628493137298774217284024733142446417789881934881 : Int) * (127941058395891705003361 : Int) * (1825803930051924616765067947961840764416951833266729860502465631754087363155307763757880664406117761 : Int) = (267941359402588623755741611080116464343187887195581486460410572243781832697456929855288135041 : Int) * 279312648673889499384102846332262290897704371275267304766122493022384677921 * 6536774967837692069363041 := rfl
  have hBridge15 : (q11EdgeS003G020082P08LogP3 * (q11EdgeS003G020082P08LogY ^ 2)) = N3.frac (267941359402588623755741611080116464343187887195581486460410572243781832697456929855288135041) (1825803930051924616765067947961840764416951833266729860502465631754087363155307763757880664406117761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1825803930051924616765067947961840764416951833266729860502465631754087363155307763757880664406117761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1825803930051924616765067947961840764416951833266729860502465631754087363155307763757880664406117761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (267941359402588623755741611080116464343187887195581486460410572243781832697456929855288135041 : Int) * 1825803930051924616765067947961840764416951833266729860502465631754087363155307763757880664406117761 = (267941359402588623755741611080116464343187887195581486460410572243781832697456929855288135041 : Int) * 1825803930051924616765067947961840764416951833266729860502465631754087363155307763757880664406117761 := rfl
  have hBridge19 : (q11EdgeS003G020082P08LogP3 * (q11EdgeS003G020082P08LogY ^ 2)) = q11EdgeS003G020082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P08LogY ^ 2) 3 q11EdgeS003G020082P08LogP3 q11EdgeS003G020082P08LogP4 q11EdgeS003G020082P08LogP3_exact hBridge19
theorem q11EdgeS003G020082P08LogP5_exact : (q11EdgeS003G020082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P08LogP5 := by
  have hBridge1 : q11EdgeS003G020082P08LogP5 = N3.frac (34280701110001198076882657877430773525683979602823977536821481357365587418101538843049674756163989166895358326872801) (11934869426143101317457334376510962001129620850031710178921163959637337265356803091179223935424606856442769084756398907071201) := rfl
  have hBridge2 : q11EdgeS003G020082P08LogP4 = N3.frac (267941359402588623755741611080116464343187887195581486460410572243781832697456929855288135041) (1825803930051924616765067947961840764416951833266729860502465631754087363155307763757880664406117761) := rfl
  have hBridge3 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt4 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge8 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge10 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge9.trans hBridge8
  have hInt11 : (1825803930051924616765067947961840764416951833266729860502465631754087363155307763757880664406117761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11934869426143101317457334376510962001129620850031710178921163959637337265356803091179223935424606856442769084756398907071201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (267941359402588623755741611080116464343187887195581486460410572243781832697456929855288135041 : Int) * (127941058395891705003361 : Int) * (11934869426143101317457334376510962001129620850031710178921163959637337265356803091179223935424606856442769084756398907071201 : Int) = (34280701110001198076882657877430773525683979602823977536821481357365587418101538843049674756163989166895358326872801 : Int) * 1825803930051924616765067947961840764416951833266729860502465631754087363155307763757880664406117761 * 6536774967837692069363041 := rfl
  have hBridge15 : (q11EdgeS003G020082P08LogP4 * (q11EdgeS003G020082P08LogY ^ 2)) = N3.frac (34280701110001198076882657877430773525683979602823977536821481357365587418101538843049674756163989166895358326872801) (11934869426143101317457334376510962001129620850031710178921163959637337265356803091179223935424606856442769084756398907071201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11934869426143101317457334376510962001129620850031710178921163959637337265356803091179223935424606856442769084756398907071201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11934869426143101317457334376510962001129620850031710178921163959637337265356803091179223935424606856442769084756398907071201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34280701110001198076882657877430773525683979602823977536821481357365587418101538843049674756163989166895358326872801 : Int) * 11934869426143101317457334376510962001129620850031710178921163959637337265356803091179223935424606856442769084756398907071201 = (34280701110001198076882657877430773525683979602823977536821481357365587418101538843049674756163989166895358326872801 : Int) * 11934869426143101317457334376510962001129620850031710178921163959637337265356803091179223935424606856442769084756398907071201 := rfl
  have hBridge19 : (q11EdgeS003G020082P08LogP4 * (q11EdgeS003G020082P08LogY ^ 2)) = q11EdgeS003G020082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P08LogY ^ 2) 4 q11EdgeS003G020082P08LogP4 q11EdgeS003G020082P08LogP5 q11EdgeS003G020082P08LogP4_exact hBridge19
theorem q11EdgeS003G020082P08LogP6_exact : (q11EdgeS003G020082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P08LogP6 := by
  have hBridge1 : q11EdgeS003G020082P08LogP6 = N3.frac (4385909182566772874372916885821038025398551087713656279796205419367677270757832941128743149870415206477841607368416123565013805352324484161) (78015555709223625518863327606959287108547652183978112836671656336265136755023138598106810494398713514316613569222743581277849476178227911626904882241) := rfl
  have hBridge2 : q11EdgeS003G020082P08LogP5 = N3.frac (34280701110001198076882657877430773525683979602823977536821481357365587418101538843049674756163989166895358326872801) (11934869426143101317457334376510962001129620850031710178921163959637337265356803091179223935424606856442769084756398907071201) := rfl
  have hBridge3 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hInt4 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge8 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge10 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge9.trans hBridge8
  have hInt11 : (11934869426143101317457334376510962001129620850031710178921163959637337265356803091179223935424606856442769084756398907071201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78015555709223625518863327606959287108547652183978112836671656336265136755023138598106810494398713514316613569222743581277849476178227911626904882241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34280701110001198076882657877430773525683979602823977536821481357365587418101538843049674756163989166895358326872801 : Int) * (127941058395891705003361 : Int) * (78015555709223625518863327606959287108547652183978112836671656336265136755023138598106810494398713514316613569222743581277849476178227911626904882241 : Int) = (4385909182566772874372916885821038025398551087713656279796205419367677270757832941128743149870415206477841607368416123565013805352324484161 : Int) * 11934869426143101317457334376510962001129620850031710178921163959637337265356803091179223935424606856442769084756398907071201 * 6536774967837692069363041 := rfl
  have hBridge15 : (q11EdgeS003G020082P08LogP5 * (q11EdgeS003G020082P08LogY ^ 2)) = N3.frac (4385909182566772874372916885821038025398551087713656279796205419367677270757832941128743149870415206477841607368416123565013805352324484161) (78015555709223625518863327606959287108547652183978112836671656336265136755023138598106810494398713514316613569222743581277849476178227911626904882241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78015555709223625518863327606959287108547652183978112836671656336265136755023138598106810494398713514316613569222743581277849476178227911626904882241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78015555709223625518863327606959287108547652183978112836671656336265136755023138598106810494398713514316613569222743581277849476178227911626904882241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4385909182566772874372916885821038025398551087713656279796205419367677270757832941128743149870415206477841607368416123565013805352324484161 : Int) * 78015555709223625518863327606959287108547652183978112836671656336265136755023138598106810494398713514316613569222743581277849476178227911626904882241 = (4385909182566772874372916885821038025398551087713656279796205419367677270757832941128743149870415206477841607368416123565013805352324484161 : Int) * 78015555709223625518863327606959287108547652183978112836671656336265136755023138598106810494398713514316613569222743581277849476178227911626904882241 := rfl
  have hBridge19 : (q11EdgeS003G020082P08LogP5 * (q11EdgeS003G020082P08LogY ^ 2)) = q11EdgeS003G020082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P08LogY ^ 2) 5 q11EdgeS003G020082P08LogP5 q11EdgeS003G020082P08LogP6 q11EdgeS003G020082P08LogP5_exact hBridge19
def q11EdgeS003G020082P08LogPositive : QI := ⟨((309678288785 : Rat) / 1099511627776), ((154839144411 : Rat) / 549755813888)⟩
theorem q11EdgeS003G020082P08LogPositive_exact : logPos q11EdgeS003G020082P08LogArgument q11EdgeS003G020082P08LogK = q11EdgeS003G020082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G020082P08LogArgument q11EdgeS003G020082P08LogK q11EdgeS003G020082P08LogDown q11EdgeS003G020082P08LogUp q11EdgeS003G020082P08LogY q11EdgeS003G020082P08LogH0 q11EdgeS003G020082P08LogP6 q11EdgeS003G020082P08LogPositive
    q11EdgeS003G020082P08LogDown_exact q11EdgeS003G020082P08LogUp_exact q11EdgeS003G020082P08LogY_exact q11EdgeS003G020082P08LogH0_exact q11EdgeS003G020082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P08LogDown = N3.frac (1457200121295) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082P08LogUp = N3.frac (91075007581) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G020082P08LogY = N3.frac (357688493519) (2556711749071) := rfl
  have hBridge7 : q11EdgeS003G020082P08LogH0 = N3.frac (5946762646612262793610390143746532588598629640078825540910526226147956459676603754188549357082176766354238157843244147221306804) (5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495) := rfl
  have hBridge8 : q11EdgeS003G020082P08LogP6 = N3.frac (4385909182566772874372916885821038025398551087713656279796205419367677270757832941128743149870415206477841607368416123565013805352324484161) (78015555709223625518863327606959287108547652183978112836671656336265136755023138598106810494398713514316613569222743581277849476178227911626904882241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1457200121295 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1457200121294 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G020082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2556711749071 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2556711749070 rfl
  have hInt15 : (0 : Int) * 2556711749071 ≤ (357688493519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357688493519 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G020082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (357688493519 : Int) * (5946762646612262793610390143746532588598629640078825540910526226147956459676603754188549357082176766354238157843244147221306804 : Int) * (15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145 : Int) = (2127088572381801647558234869542543100195683231307616292139106429400402852462129066766002005814699801042510292579895733171303080621264603276 : Int) * 2556711749071 * 5907760365940835152141380516372926190559162320765696538565976160020481946351617530133715848035180393939170696954417459000244495 := rfl
  have hBridge21 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogH0) = N3.frac (2127088572381801647558234869542543100195683231307616292139106429400402852462129066766002005814699801042510292579895733171303080621264603276) (15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2127088572381801647558234869542543100195683231307616292139106429400402852462129066766002005814699801042510292579895733171303080621264603276 : Int) * (15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145 : Int) = (4254177144763603295116469739085086200391366462615232584278212858800805704924258133532004011629399602085020585159791466342606161242529206552 : Int) * 1 * 15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogH0)) = N3.frac (4254177144763603295116469739085086200391366462615232584278212858800805704924258133532004011629399602085020585159791466342606161242529206552) (15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (78015555709223625518863327606959287108547652183978112836671656336265136755023138598106810494398713514316613569222743581277849476178227911626904882241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (199463287892075175487808968229788159775182130049849233953428587821623057520534217930241714388411273077640674277841092875682228983469098232464895598656536396148111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (357688493519 : Int) * (4385909182566772874372916885821038025398551087713656279796205419367677270757832941128743149870415206477841607368416123565013805352324484161 : Int) * (199463287892075175487808968229788159775182130049849233953428587821623057520534217930241714388411273077640674277841092875682228983469098232464895598656536396148111 : Int) = (1568789248223457727059882082703124022741622198129656544763678672786288108539546736181413152707039655272088494594306253259079543690910443764406866652559 : Int) * 2556711749071 * 78015555709223625518863327606959287108547652183978112836671656336265136755023138598106810494398713514316613569222743581277849476178227911626904882241 := rfl
  have hBridge31 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogP6) = N3.frac (1568789248223457727059882082703124022741622198129656544763678672786288108539546736181413152707039655272088494594306253259079543690910443764406866652559) (199463287892075175487808968229788159775182130049849233953428587821623057520534217930241714388411273077640674277841092875682228983469098232464895598656536396148111) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2556711749071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (357688493519 : Int) * (357688493519 : Int) * (6536774967837692069363041 : Int) = (127941058395891705003361 : Int) * 2556711749071 * 2556711749071 := rfl
  have hBridge36 : (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) = N3.frac (127941058395891705003361) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G020082P08LogY ^ 2) = (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogY) := pow_two q11EdgeS003G020082P08LogY
  have hBridge38 : (q11EdgeS003G020082P08LogY ^ 2) = N3.frac (127941058395891705003361) (6536774967837692069363041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6536774967837692069363041 - (127941058395891705003361 : Int) * 1) * (6536774967837692069363041 : Int) = (6408833909441800364359680 : Int) * 1 * 6536774967837692069363041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G020082P08LogY ^ 2)) = N3.frac (6408833909441800364359680) (6536774967837692069363041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (199463287892075175487808968229788159775182130049849233953428587821623057520534217930241714388411273077640674277841092875682228983469098232464895598656536396148111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6536774967837692069363041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (195559291764076571508733457741099264113304363337667833002923482259419540670571946634195988097844961895958067543676525501453348561582794570526750558355526548193280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6408833909441800364359680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1568789248223457727059882082703124022741622198129656544763678672786288108539546736181413152707039655272088494594306253259079543690910443764406866652559 : Int) * 6536774967837692069363041 * (195559291764076571508733457741099264113304363337667833002923482259419540670571946634195988097844961895958067543676525501453348561582794570526750558355526548193280 : Int) = (1568789248223457727059882082703124022741622198129656544763678672786288108539546736181413152707039655272088494594306253259079543690910443764406866652559 : Int) * 199463287892075175487808968229788159775182130049849233953428587821623057520534217930241714388411273077640674277841092875682228983469098232464895598656536396148111 * (6408833909441800364359680 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogP6) / ((1 : Rat) - (q11EdgeS003G020082P08LogY ^ 2))) = N3.frac (1568789248223457727059882082703124022741622198129656544763678672786288108539546736181413152707039655272088494594306253259079543690910443764406866652559) (195559291764076571508733457741099264113304363337667833002923482259419540670571946634195988097844961895958067543676525501453348561582794570526750558355526548193280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (195559291764076571508733457741099264113304363337667833002923482259419540670571946634195988097844961895958067543676525501453348561582794570526750558355526548193280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (97779645882038285754366728870549632056652181668833916501461741129709770335285973317097994048922480947979033771838262750726674280791397285263375279177763274096640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1568789248223457727059882082703124022741622198129656544763678672786288108539546736181413152707039655272088494594306253259079543690910443764406866652559 : Int) * (97779645882038285754366728870549632056652181668833916501461741129709770335285973317097994048922480947979033771838262750726674280791397285263375279177763274096640 : Int) = (1568789248223457727059882082703124022741622198129656544763678672786288108539546736181413152707039655272088494594306253259079543690910443764406866652559 : Int) * 1 * 195559291764076571508733457741099264113304363337667833002923482259419540670571946634195988097844961895958067543676525501453348561582794570526750558355526548193280 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogP6) / ((1 : Rat) - (q11EdgeS003G020082P08LogY ^ 2)))) = N3.frac (1568789248223457727059882082703124022741622198129656544763678672786288108539546736181413152707039655272088494594306253259079543690910443764406866652559) (97779645882038285754366728870549632056652181668833916501461741129709770335285973317097994048922480947979033771838262750726674280791397285263375279177763274096640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G020082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G020082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G020082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G020082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((91075007581 : Int) * 1099511627776 - (1457200121295 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G020082P08LogUp - q11EdgeS003G020082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1457200121295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1457200121295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1457200121295 : Int) = (1 : Int) * 1099511627776 * (1457200121295 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G020082P08LogUp - q11EdgeS003G020082P08LogDown) / q11EdgeS003G020082P08LogDown) = N3.frac (1) (1457200121295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (97779645882038285754366728870549632056652181668833916501461741129709770335285973317097994048922480947979033771838262750726674280791397285263375279177763274096640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4254177144763603295116469739085086200391366462615232584278212858800805704924258133532004011629399602085020585159791466342606161242529206552 : Int) * 97779645882038285754366728870549632056652181668833916501461741129709770335285973317097994048922480947979033771838262750726674280791397285263375279177763274096640 - (1568789248223457727059882082703124022741622198129656544763678672786288108539546736181413152707039655272088494594306253259079543690910443764406866652559 : Int) * 15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145) * (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 : Int) = (181762098270534521624216835223961522677935557466653892533954131446924085109211151602513957396043230889531586324141372170439949726276566326526812748348365946363933 : Int) * 15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145 * 97779645882038285754366728870549632056652181668833916501461741129709770335285973317097994048922480947979033771838262750726674280791397285263375279177763274096640 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogP6) / ((1 : Rat) - (q11EdgeS003G020082P08LogY ^ 2))))) = N3.frac (181762098270534521624216835223961522677935557466653892533954131446924085109211151602513957396043230889531586324141372170439949726276566326526812748348365946363933) (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G020082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((181762098270534521624216835223961522677935557466653892533954131446924085109211151602513957396043230889531586324141372170439949726276566326526812748348365946363933 : Int) * 1 + (0 : Int) * 645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824) * (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 : Int) = (181762098270534521624216835223961522677935557466653892533954131446924085109211151602513957396043230889531586324141372170439949726276566326526812748348365946363933 : Int) * 645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogP6) / ((1 : Rat) - (q11EdgeS003G020082P08LogY ^ 2))))) + ((q11EdgeS003G020082P08LogK : Rat) * L2.lo)) = N3.frac (181762098270534521624216835223961522677935557466653892533954131446924085109211151602513957396043230889531586324141372170439949726276566326526812748348365946363933) (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (97779645882038285754366728870549632056652181668833916501461741129709770335285973317097994048922480947979033771838262750726674280791397285263375279177763274096640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3226728314107263429894102052728137857869521995071519244548237457280422421064437119464233803614441871283308114470662670773980251266116110413691384212866188045189120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4254177144763603295116469739085086200391366462615232584278212858800805704924258133532004011629399602085020585159791466342606161242529206552 : Int) * 97779645882038285754366728870549632056652181668833916501461741129709770335285973317097994048922480947979033771838262750726674280791397285263375279177763274096640 + (1568789248223457727059882082703124022741622198129656544763678672786288108539546736181413152707039655272088494594306253259079543690910443764406866652559 : Int) * 15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145) * (3226728314107263429894102052728137857869521995071519244548237457280422421064437119464233803614441871283308114470662670773980251266116110413691384212866188045189120 : Int) = (908810491456212698503832386105759830848083972834216527746327989189023217949950773176179871568189422526322548868664701495423961346482081516234153030192682930888559 : Int) * 15104440338296923658333869371092385273574900944629463541094627314216454580241022442638197694338538103729223920189558754360414533828089114145 * 97779645882038285754366728870549632056652181668833916501461741129709770335285973317097994048922480947979033771838262750726674280791397285263375279177763274096640 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogP6) / ((1 : Rat) - (q11EdgeS003G020082P08LogY ^ 2))))) = N3.frac (908810491456212698503832386105759830848083972834216527746327989189023217949950773176179871568189422526322548868664701495423961346482081516234153030192682930888559) (3226728314107263429894102052728137857869521995071519244548237457280422421064437119464233803614441871283308114470662670773980251266116110413691384212866188045189120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3226728314107263429894102052728137857869521995071519244548237457280422421064437119464233803614441871283308114470662670773980251266116110413691384212866188045189120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1457200121295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((908810491456212698503832386105759830848083972834216527746327989189023217949950773176179871568189422526322548868664701495423961346482081516234153030192682930888559 : Int) * 1457200121295 + (1 : Int) * 3226728314107263429894102052728137857869521995071519244548237457280422421064437119464233803614441871283308114470662670773980251266116110413691384212866188045189120) * (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 : Int) = (181762098291685406574979979264970309571757656911681355427033264544557672889912880101943291044099635767524164603867327481176227406802709911829962618797074047950819 : Int) * 3226728314107263429894102052728137857869521995071519244548237457280422421064437119464233803614441871283308114470662670773980251266116110413691384212866188045189120 * 1457200121295 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogP6) / ((1 : Rat) - (q11EdgeS003G020082P08LogY ^ 2))))) + ((q11EdgeS003G020082P08LogUp - q11EdgeS003G020082P08LogDown) / q11EdgeS003G020082P08LogDown)) = N3.frac (181762098291685406574979979264970309571757656911681355427033264544557672889912880101943291044099635767524164603867327481176227406802709911829962618797074047950819) (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G020082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((181762098291685406574979979264970309571757656911681355427033264544557672889912880101943291044099635767524164603867327481176227406802709911829962618797074047950819 : Int) * 1 + (0 : Int) * 645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824) * (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 : Int) = (181762098291685406574979979264970309571757656911681355427033264544557672889912880101943291044099635767524164603867327481176227406802709911829962618797074047950819 : Int) * 645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogP6) / ((1 : Rat) - (q11EdgeS003G020082P08LogY ^ 2))))) + ((q11EdgeS003G020082P08LogUp - q11EdgeS003G020082P08LogDown) / q11EdgeS003G020082P08LogDown)) + ((q11EdgeS003G020082P08LogK : Rat) * L2.hi)) = N3.frac (181762098291685406574979979264970309571757656911681355427033264544557672889912880101943291044099635767524164603867327481176227406802709911829962618797074047950819) (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (309678288785 : Int) * 645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 ≤ (181762098270534521624216835223961522677935557466653892533954131446924085109211151602513957396043230889531586324141372170439949726276566326526812748348365946363933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47623506881056387679992789886639941457155551635657185239619919291990954787924167388585774641461152788198086613848090502919736037111353817987038392296494667399168 rfl
  have hInt114 : (181762098270534521624216835223961522677935557466653892533954131446924085109211151602513957396043230889531586324141372170439949726276566326526812748348365946363933 : Int) * 1099511627776 < ((309678288785 : Int)+1) * 645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597722155940396298298827620658987630116748847378646663670027572164093529424963256504260986081427221468463536280284443651876314216111868264751238450276742941638655 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogP6) / ((1 : Rat) - (q11EdgeS003G020082P08LogY ^ 2))))) + ((q11EdgeS003G020082P08LogK : Rat) * L2.lo))) = N3.frac (309678288785) 1099511627776 := root129_rdn_cert (309678288785 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((309678288822 : Int)-1) * 645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 < (181762098291685406574979979264970309571757656911681355427033264544557672889912880101943291044099635767524164603867327481176227406802709911829962618797074047950819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70823586425245810399583784989478803760489141713594501450373461243290345068333433703608414681606103136966645329353422500699756521642383316551636351735735296983039 rfl
  have hInt118 : (181762098291685406574979979264970309571757656911681355427033264544557672889912880101943291044099635767524164603867327481176227406802709911829962618797074047950819 : Int) * 1099511627776 ≤ (309678288822 : Int) * 645345662821452685978820410545627571573904399014303848909647491456084484212887423892846760722888374256661622894132534154796050253223222082738276842573237609037824 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574522076396206875579236625556148767813415257300709347459274030212794139144553990189238346041282271119694977564779111654096293731580838766186640490837502312054784 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogP6) / ((1 : Rat) - (q11EdgeS003G020082P08LogY ^ 2))))) + ((q11EdgeS003G020082P08LogUp - q11EdgeS003G020082P08LogDown) / q11EdgeS003G020082P08LogDown)) + ((q11EdgeS003G020082P08LogK : Rat) * L2.hi))) = N3.frac (309678288822) 1099511627776 := root129_rup_cert (309678288822 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G020082P08LogPositive.lo = N3.frac (309678288785) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G020082P08LogPositive.hi = N3.frac (154839144411) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (309678288785 : Int) * 1099511627776 = (309678288785 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogP6) / ((1 : Rat) - (q11EdgeS003G020082P08LogY ^ 2))))) + ((q11EdgeS003G020082P08LogK : Rat) * L2.lo))) = q11EdgeS003G020082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (309678288822 : Int) * 549755813888 = (154839144411 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G020082P08LogY * q11EdgeS003G020082P08LogP6) / ((1 : Rat) - (q11EdgeS003G020082P08LogY ^ 2))))) + ((q11EdgeS003G020082P08LogUp - q11EdgeS003G020082P08LogDown) / q11EdgeS003G020082P08LogDown)) + ((q11EdgeS003G020082P08LogK : Rat) * L2.hi))) = q11EdgeS003G020082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G020082P08LogValue : QI := ⟨((309678288785 : Rat) / 1099511627776), ((154839144411 : Rat) / 549755813888)⟩
theorem q11EdgeS003G020082P08LogValue_exact : logI q11EdgeS003G020082P08LogArgument = q11EdgeS003G020082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G020082P08LogArgument q11EdgeS003G020082P08LogK q11EdgeS003G020082P08LogPositive q11EdgeS003G020082P08LogValue q11EdgeS003G020082P08LogK_exact q11EdgeS003G020082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P08LogArgument = N3.frac (2149707981886462139638024026629360354389361) (1622034535864611819557033574258384025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1622034535864611819557033574258384025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1622034535864611819557033574258384024999999 rfl
  have hInt7 : (0 : Int) * 1622034535864611819557033574258384025000000 < (2149707981886462139638024026629360354389361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2149707981886462139638024026629360354389360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G020082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P08LogPositive.lo = N3.frac (309678288785) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G020082P08LogPositive.hi = N3.frac (154839144411) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G020082P08LogValue.lo = N3.frac (309678288785) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G020082P08LogValue.hi = N3.frac (154839144411) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (309678288785 : Int) * 1099511627776 = (309678288785 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G020082P08LogPositive.lo = q11EdgeS003G020082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (154839144411 : Int) * 549755813888 = (154839144411 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G020082P08LogPositive.hi = q11EdgeS003G020082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G020082P08AtanMagnitude : Rat := ((1412467606626447740519 : Rat) / 393247049725000000000)
def q11EdgeS003G020082P08AtanReduced : Rat := ((393247049725000000000 : Rat) / 1412467606626447740519)
def q11EdgeS003G020082P08AtanRatio : Rat := ((160520592273552259481 : Rat) / 6043117476230790962076)
def q11EdgeS003G020082P08AtanDown : Rat := ((29205829341 : Rat) / 1099511627776)
def q11EdgeS003G020082P08AtanUp : Rat := ((14602914671 : Rat) / 549755813888)
def q11EdgeS003G020082P08AtanIndex : Nat := 1
theorem q11EdgeS003G020082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G020082P08AtanArgument = q11EdgeS003G020082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G020082P08AtanArgument = N3.frac (1412467606626447740519) (393247049725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (0 : Int) * 393247049725000000000 ≤ (1412467606626447740519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1412467606626447740519 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G020082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G020082P08AtanMagnitude = N3.frac (1412467606626447740519) (393247049725000000000) := rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1412467606626447740519 : Int) * 393247049725000000000 = (1412467606626447740519 : Int) * 393247049725000000000 := rfl
  have hBridge11 : q11EdgeS003G020082P08AtanArgument = q11EdgeS003G020082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G020082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G020082P08AtanMagnitude = q11EdgeS003G020082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G020082P08AtanMagnitude = N3.frac (1412467606626447740519) (393247049725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt5 : (1 : Int) * 393247049725000000000 < (1412467606626447740519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019220556901447740518 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G020082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (393247049725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1412467606626447740519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1412467606626447740519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 393247049725000000000 * (1412467606626447740519 : Int) = (393247049725000000000 : Int) * 1 * (1412467606626447740519 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G020082P08AtanMagnitude) = N3.frac (393247049725000000000) (1412467606626447740519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G020082P08AtanReduced = N3.frac (393247049725000000000) (1412467606626447740519) := rfl
  have hInt14 : (1412467606626447740519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1412467606626447740519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (393247049725000000000 : Int) * 1412467606626447740519 = (393247049725000000000 : Int) * 1412467606626447740519 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G020082P08AtanMagnitude) = q11EdgeS003G020082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G020082P08AtanIndex_exact : atIdx q11EdgeS003G020082P08AtanReduced = q11EdgeS003G020082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G020082P08AtanReduced = N3.frac (393247049725000000000) (1412467606626447740519) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1412467606626447740519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1412467606626447740518 rfl
  have hInt12 : (1 : Int) * 1412467606626447740519 ≤ (393247049725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1733508791173552259481 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G020082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1412467606626447740519 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1412467606626447740518 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (393247049725000000000 : Int) * 8 < (3 : Int) * 1412467606626447740519 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1091426422079343221556 rfl
  have hBridge25 : q11EdgeS003G020082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G020082P08AtanIndex]
theorem q11EdgeS003G020082P08AtanRatio_exact : (q11EdgeS003G020082P08AtanReduced - (q11EdgeS003G020082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G020082P08AtanReduced * ((q11EdgeS003G020082P08AtanIndex : Rat) / 4)) = q11EdgeS003G020082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G020082P08AtanReduced = N3.frac (393247049725000000000) (1412467606626447740519) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G020082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G020082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G020082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G020082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1412467606626447740519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5649870426505790962076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((393247049725000000000 : Int) * 4 - (1 : Int) * 1412467606626447740519) * (5649870426505790962076 : Int) = (160520592273552259481 : Int) * 1412467606626447740519 * 4 := rfl
  have hBridge16 : (q11EdgeS003G020082P08AtanReduced - ((q11EdgeS003G020082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (160520592273552259481) (5649870426505790962076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1412467606626447740519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1412467606626447740519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393247049725000000000 : Int) * (1 : Int) * (1412467606626447740519 : Int) = (98311762431250000000 : Int) * 1412467606626447740519 * 4 := rfl
  have hBridge22 : (q11EdgeS003G020082P08AtanReduced * ((q11EdgeS003G020082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (98311762431250000000) (1412467606626447740519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1412467606626447740519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1412467606626447740519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1412467606626447740519 + (98311762431250000000 : Int) * 1) * (1412467606626447740519 : Int) = (1510779369057697740519 : Int) * 1 * 1412467606626447740519 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G020082P08AtanReduced * ((q11EdgeS003G020082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1510779369057697740519) (1412467606626447740519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5649870426505790962076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1412467606626447740519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6043117476230790962076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1510779369057697740519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (160520592273552259481 : Int) * 1412467606626447740519 * (6043117476230790962076 : Int) = (160520592273552259481 : Int) * 5649870426505790962076 * (1510779369057697740519 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082P08AtanReduced - ((q11EdgeS003G020082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P08AtanReduced * ((q11EdgeS003G020082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (160520592273552259481) (6043117476230790962076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G020082P08AtanRatio = N3.frac (160520592273552259481) (6043117476230790962076) := rfl
  have hInt35 : (6043117476230790962076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6043117476230790962076 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (160520592273552259481 : Int) * 6043117476230790962076 = (160520592273552259481 : Int) * 6043117476230790962076 := rfl
  have hBridge38 : ((q11EdgeS003G020082P08AtanReduced - ((q11EdgeS003G020082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G020082P08AtanReduced * ((q11EdgeS003G020082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G020082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G020082P08AtanDown_exact : rdn q11EdgeS003G020082P08AtanRatio = q11EdgeS003G020082P08AtanDown := by
  have hBridge1 : q11EdgeS003G020082P08AtanRatio = N3.frac (160520592273552259481) (6043117476230790962076) := rfl
  have hInt2 : 0 < (6043117476230790962076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29205829341 : Int) * 6043117476230790962076 ≤ (160520592273552259481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3849948727920179872340 rfl
  have hInt4 : (160520592273552259481 : Int) * 1099511627776 < ((29205829341 : Int)+1) * 6043117476230790962076 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2193168748310611089735 rfl
  have hBridge5 : (rdn q11EdgeS003G020082P08AtanRatio) = N3.frac (29205829341) 1099511627776 := root129_rdn_cert (29205829341 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29205829341 : Int) * 1099511627776 = (29205829341 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G020082P08AtanRatio) = q11EdgeS003G020082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G020082P08AtanUp_exact : rup q11EdgeS003G020082P08AtanRatio = q11EdgeS003G020082P08AtanUp := by
  have hBridge1 : q11EdgeS003G020082P08AtanRatio = N3.frac (160520592273552259481) (6043117476230790962076) := rfl
  have hInt2 : 0 < (6043117476230790962076 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29205829342 : Int)-1) * 6043117476230790962076 < (160520592273552259481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3849948727920179872339 rfl
  have hInt4 : (160520592273552259481 : Int) * 1099511627776 ≤ (29205829342 : Int) * 6043117476230790962076 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2193168748310611089736 rfl
  have hBridge5 : (rup q11EdgeS003G020082P08AtanRatio) = N3.frac (29205829342) 1099511627776 := root129_rup_cert (29205829342 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G020082P08AtanUp = N3.frac (14602914671) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29205829342 : Int) * 549755813888 = (14602914671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G020082P08AtanRatio) = q11EdgeS003G020082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G020082P08AtanH0 : Rat := ((993932484411626061222359690800502769909251450900968577313298775269244105235197408751342637694990609705771197051343291606437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G020082P08AtanH1 : Rat := ((822007047312417688041049484507275451038317777990807450679628925389396079800145933857776261055434249 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G020082P08AtanH2 : Rat := ((135978696813664872976436579088972686475377405304561124044184281015638800277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G020082P08AtanH3 : Rat := ((16067700699388539226277937727699836037434056563895 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G020082P08AtanH4 : Rat := ((13290507191553460373319407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G020082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G020082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G020082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G020082P08AtanP1 : Rat := ((852980467495616494281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G020082P08AtanP2 : Rat := ((727575677929040466735056127857388505706961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G020082P08AtanP3 : Rat := ((620607841898353036996879123616419473132801154053096172318390041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G020082P08AtanP4 : Rat := ((529366367113902822953425072548966934645396135245968892181319348918509495266403855521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G020082P08AtanP5 : Rat := ((451539171297272975174692202560212649279715555699239779947407670896732940924576554888648951338260046775401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G020082P08AtanP6 : Rat := ((385154093425731159299890732372632474188037914377386062525036039915229645127894893323500622479886095248678796861418322207981681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G020082P08AtanH6_exact : hsum (-q11EdgeS003G020082P08AtanDown ^ 2) 6 0 = q11EdgeS003G020082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29205829341 : Int) * (29205829341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08AtanDown ^ 2) = (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) := pow_two q11EdgeS003G020082P08AtanDown
  have hBridge8 : (q11EdgeS003G020082P08AtanDown ^ 2) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P08AtanDown ^ 2)) = N3.frac (-852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G020082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G020082P08AtanH5_exact : hsum (-q11EdgeS003G020082P08AtanDown ^ 2) 5 1 = q11EdgeS003G020082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29205829341 : Int) * (29205829341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08AtanDown ^ 2) = (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) := pow_two q11EdgeS003G020082P08AtanDown
  have hBridge8 : (q11EdgeS003G020082P08AtanDown ^ 2) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P08AtanDown ^ 2)) = N3.frac (-852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-852980467495616494281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH6)) = q11EdgeS003G020082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P08AtanDown ^ 2) 5 0 q11EdgeS003G020082P08AtanH6 q11EdgeS003G020082P08AtanH5 q11EdgeS003G020082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_233c26a714d356c3 : q11EdgeS003G020082P08AtanH4 = N3.frac (13290507191553460373319407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanH4_exact : hsum (-q11EdgeS003G020082P08AtanDown ^ 2) 4 2 = q11EdgeS003G020082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29205829341 : Int) * (29205829341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08AtanDown ^ 2) = (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) := pow_two q11EdgeS003G020082P08AtanDown
  have hBridge8 : (q11EdgeS003G020082P08AtanDown ^ 2) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P08AtanDown ^ 2)) = N3.frac (-852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P08AtanH4 = N3.frac (13290507191553460373319407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_233c26a714d356c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-852980467495616494281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-852980467495616494281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH5) = N3.frac (-852980467495616494281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-852980467495616494281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13290507191553460373319407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH5)) = N3.frac (13290507191553460373319407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13290507191553460373319407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13290507191553460373319407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH5)) = q11EdgeS003G020082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P08AtanDown ^ 2) 4 1 q11EdgeS003G020082P08AtanH5 q11EdgeS003G020082P08AtanH4 q11EdgeS003G020082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d59eb62164e96c6b : q11EdgeS003G020082P08AtanH3 = N3.frac (16067700699388539226277937727699836037434056563895) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanH3_exact : hsum (-q11EdgeS003G020082P08AtanDown ^ 2) 3 3 = q11EdgeS003G020082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29205829341 : Int) * (29205829341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08AtanDown ^ 2) = (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) := pow_two q11EdgeS003G020082P08AtanDown
  have hBridge8 : (q11EdgeS003G020082P08AtanDown ^ 2) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P08AtanDown ^ 2)) = N3.frac (-852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P08AtanH3 = N3.frac (16067700699388539226277937727699836037434056563895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d59eb62164e96c6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P08AtanH4 = N3.frac (13290507191553460373319407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_233c26a714d356c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-852980467495616494281 : Int) * (13290507191553460373319407 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1259615893056124851799347454182454111600201263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH4) = N3.frac (-1259615893056124851799347454182454111600201263) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1259615893056124851799347454182454111600201263 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16067700699388539226277937727699836037434056563895 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH4)) = N3.frac (16067700699388539226277937727699836037434056563895) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16067700699388539226277937727699836037434056563895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16067700699388539226277937727699836037434056563895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH4)) = q11EdgeS003G020082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P08AtanDown ^ 2) 3 2 q11EdgeS003G020082P08AtanH4 q11EdgeS003G020082P08AtanH3 q11EdgeS003G020082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c9fb03b10a6cea50 : q11EdgeS003G020082P08AtanH2 = N3.frac (135978696813664872976436579088972686475377405304561124044184281015638800277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanH2_exact : hsum (-q11EdgeS003G020082P08AtanDown ^ 2) 2 4 = q11EdgeS003G020082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29205829341 : Int) * (29205829341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08AtanDown ^ 2) = (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) := pow_two q11EdgeS003G020082P08AtanDown
  have hBridge8 : (q11EdgeS003G020082P08AtanDown ^ 2) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P08AtanDown ^ 2)) = N3.frac (-852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P08AtanH2 = N3.frac (135978696813664872976436579088972686475377405304561124044184281015638800277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c9fb03b10a6cea50
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P08AtanH3 = N3.frac (16067700699388539226277937727699836037434056563895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d59eb62164e96c6b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-852980467495616494281 : Int) * (16067700699388539226277937727699836037434056563895 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-13705434854144080295465693646407848667770950972307146235879296778584495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH3) = N3.frac (-13705434854144080295465693646407848667770950972307146235879296778584495) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-13705434854144080295465693646407848667770950972307146235879296778584495 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135978696813664872976436579088972686475377405304561124044184281015638800277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH3)) = N3.frac (135978696813664872976436579088972686475377405304561124044184281015638800277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135978696813664872976436579088972686475377405304561124044184281015638800277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135978696813664872976436579088972686475377405304561124044184281015638800277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH3)) = q11EdgeS003G020082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P08AtanDown ^ 2) 2 3 q11EdgeS003G020082P08AtanH3 q11EdgeS003G020082P08AtanH2 q11EdgeS003G020082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3af5bd97037916b7 : q11EdgeS003G020082P08AtanH1 = N3.frac (822007047312417688041049484507275451038317777990807450679628925389396079800145933857776261055434249) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanH1_exact : hsum (-q11EdgeS003G020082P08AtanDown ^ 2) 1 5 = q11EdgeS003G020082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29205829341 : Int) * (29205829341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08AtanDown ^ 2) = (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) := pow_two q11EdgeS003G020082P08AtanDown
  have hBridge8 : (q11EdgeS003G020082P08AtanDown ^ 2) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P08AtanDown ^ 2)) = N3.frac (-852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P08AtanH1 = N3.frac (822007047312417688041049484507275451038317777990807450679628925389396079800145933857776261055434249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3af5bd97037916b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P08AtanH2 = N3.frac (135978696813664872976436579088972686475377405304561124044184281015638800277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c9fb03b10a6cea50
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-852980467495616494281 : Int) * (135978696813664872976436579088972686475377405304561124044184281015638800277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-115987172377564560344624122667371027907821038834621916660697874052838208466892633688047471715837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH2) = N3.frac (-115987172377564560344624122667371027907821038834621916660697874052838208466892633688047471715837) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-115987172377564560344624122667371027907821038834621916660697874052838208466892633688047471715837 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822007047312417688041049484507275451038317777990807450679628925389396079800145933857776261055434249 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH2)) = N3.frac (822007047312417688041049484507275451038317777990807450679628925389396079800145933857776261055434249) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822007047312417688041049484507275451038317777990807450679628925389396079800145933857776261055434249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822007047312417688041049484507275451038317777990807450679628925389396079800145933857776261055434249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH2)) = q11EdgeS003G020082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P08AtanDown ^ 2) 1 4 q11EdgeS003G020082P08AtanH2 q11EdgeS003G020082P08AtanH1 q11EdgeS003G020082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7aab73122248378a : q11EdgeS003G020082P08AtanH0 = N3.frac (993932484411626061222359690800502769909251450900968577313298775269244105235197408751342637694990609705771197051343291606437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanH0_exact : hsum (-q11EdgeS003G020082P08AtanDown ^ 2) 0 6 = q11EdgeS003G020082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29205829341 : Int) * (29205829341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G020082P08AtanDown ^ 2) = (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) := pow_two q11EdgeS003G020082P08AtanDown
  have hBridge8 : (q11EdgeS003G020082P08AtanDown ^ 2) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G020082P08AtanDown ^ 2)) = N3.frac (-852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G020082P08AtanH0 = N3.frac (993932484411626061222359690800502769909251450900968577313298775269244105235197408751342637694990609705771197051343291606437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7aab73122248378a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G020082P08AtanH1 = N3.frac (822007047312417688041049484507275451038317777990807450679628925389396079800145933857776261055434249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3af5bd97037916b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-852980467495616494281 : Int) * (822007047312417688041049484507275451038317777990807450679628925389396079800145933857776261055434249 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-233718651833745795169190420656801707685279338282475126505076998905229241286451181070823317862455397051524158164493343323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH1) = N3.frac (-233718651833745795169190420656801707685279338282475126505076998905229241286451181070823317862455397051524158164493343323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-233718651833745795169190420656801707685279338282475126505076998905229241286451181070823317862455397051524158164493343323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993932484411626061222359690800502769909251450900968577313298775269244105235197408751342637694990609705771197051343291606437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH1)) = N3.frac (993932484411626061222359690800502769909251450900968577313298775269244105235197408751342637694990609705771197051343291606437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993932484411626061222359690800502769909251450900968577313298775269244105235197408751342637694990609705771197051343291606437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993932484411626061222359690800502769909251450900968577313298775269244105235197408751342637694990609705771197051343291606437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G020082P08AtanDown ^ 2)) * q11EdgeS003G020082P08AtanH1)) = q11EdgeS003G020082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G020082P08AtanDown ^ 2) 0 5 q11EdgeS003G020082P08AtanH1 q11EdgeS003G020082P08AtanH0 q11EdgeS003G020082P08AtanH1_exact hBridge33
theorem q11EdgeS003G020082P08AtanP0_exact : (q11EdgeS003G020082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G020082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G020082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G020082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_87634fffc8358ce0 : q11EdgeS003G020082P08AtanP1 = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanP1_exact : (q11EdgeS003G020082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G020082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G020082P08AtanP1 = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87634fffc8358ce0
  have hBridge2 : q11EdgeS003G020082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29205829341 : Int) * (29205829341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P08AtanDown ^ 2) = (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) := pow_two q11EdgeS003G020082P08AtanDown
  have hBridge10 : (q11EdgeS003G020082P08AtanDown ^ 2) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (852980467495616494281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P08AtanP0 * (q11EdgeS003G020082P08AtanDown ^ 2)) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (852980467495616494281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (852980467495616494281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P08AtanP0 * (q11EdgeS003G020082P08AtanDown ^ 2)) = q11EdgeS003G020082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P08AtanDown ^ 2) 0 q11EdgeS003G020082P08AtanP0 q11EdgeS003G020082P08AtanP1 q11EdgeS003G020082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fe757bbf00b273d6 : q11EdgeS003G020082P08AtanP2 = N3.frac (727575677929040466735056127857388505706961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanP2_exact : (q11EdgeS003G020082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G020082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G020082P08AtanP2 = N3.frac (727575677929040466735056127857388505706961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe757bbf00b273d6
  have hBridge2 : q11EdgeS003G020082P08AtanP1 = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_87634fffc8358ce0
  have hBridge3 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29205829341 : Int) * (29205829341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P08AtanDown ^ 2) = (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) := pow_two q11EdgeS003G020082P08AtanDown
  have hBridge10 : (q11EdgeS003G020082P08AtanDown ^ 2) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (852980467495616494281 : Int) * (852980467495616494281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (727575677929040466735056127857388505706961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P08AtanP1 * (q11EdgeS003G020082P08AtanDown ^ 2)) = N3.frac (727575677929040466735056127857388505706961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (727575677929040466735056127857388505706961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (727575677929040466735056127857388505706961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P08AtanP1 * (q11EdgeS003G020082P08AtanDown ^ 2)) = q11EdgeS003G020082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P08AtanDown ^ 2) 1 q11EdgeS003G020082P08AtanP1 q11EdgeS003G020082P08AtanP2 q11EdgeS003G020082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5a1837e87d9c9fc0 : q11EdgeS003G020082P08AtanP3 = N3.frac (620607841898353036996879123616419473132801154053096172318390041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanP3_exact : (q11EdgeS003G020082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G020082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G020082P08AtanP3 = N3.frac (620607841898353036996879123616419473132801154053096172318390041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a1837e87d9c9fc0
  have hBridge2 : q11EdgeS003G020082P08AtanP2 = N3.frac (727575677929040466735056127857388505706961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fe757bbf00b273d6
  have hBridge3 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29205829341 : Int) * (29205829341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P08AtanDown ^ 2) = (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) := pow_two q11EdgeS003G020082P08AtanDown
  have hBridge10 : (q11EdgeS003G020082P08AtanDown ^ 2) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (727575677929040466735056127857388505706961 : Int) * (852980467495616494281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (620607841898353036996879123616419473132801154053096172318390041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P08AtanP2 * (q11EdgeS003G020082P08AtanDown ^ 2)) = N3.frac (620607841898353036996879123616419473132801154053096172318390041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (620607841898353036996879123616419473132801154053096172318390041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (620607841898353036996879123616419473132801154053096172318390041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P08AtanP2 * (q11EdgeS003G020082P08AtanDown ^ 2)) = q11EdgeS003G020082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P08AtanDown ^ 2) 2 q11EdgeS003G020082P08AtanP2 q11EdgeS003G020082P08AtanP3 q11EdgeS003G020082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f7222946341c60b0 : q11EdgeS003G020082P08AtanP4 = N3.frac (529366367113902822953425072548966934645396135245968892181319348918509495266403855521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanP4_exact : (q11EdgeS003G020082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G020082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G020082P08AtanP4 = N3.frac (529366367113902822953425072548966934645396135245968892181319348918509495266403855521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7222946341c60b0
  have hBridge2 : q11EdgeS003G020082P08AtanP3 = N3.frac (620607841898353036996879123616419473132801154053096172318390041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a1837e87d9c9fc0
  have hBridge3 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29205829341 : Int) * (29205829341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P08AtanDown ^ 2) = (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) := pow_two q11EdgeS003G020082P08AtanDown
  have hBridge10 : (q11EdgeS003G020082P08AtanDown ^ 2) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (620607841898353036996879123616419473132801154053096172318390041 : Int) * (852980467495616494281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (529366367113902822953425072548966934645396135245968892181319348918509495266403855521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P08AtanP3 * (q11EdgeS003G020082P08AtanDown ^ 2)) = N3.frac (529366367113902822953425072548966934645396135245968892181319348918509495266403855521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (529366367113902822953425072548966934645396135245968892181319348918509495266403855521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (529366367113902822953425072548966934645396135245968892181319348918509495266403855521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P08AtanP3 * (q11EdgeS003G020082P08AtanDown ^ 2)) = q11EdgeS003G020082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P08AtanDown ^ 2) 3 q11EdgeS003G020082P08AtanP3 q11EdgeS003G020082P08AtanP4 q11EdgeS003G020082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ba4e5aada66c65ee : q11EdgeS003G020082P08AtanP5 = N3.frac (451539171297272975174692202560212649279715555699239779947407670896732940924576554888648951338260046775401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanP5_exact : (q11EdgeS003G020082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G020082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G020082P08AtanP5 = N3.frac (451539171297272975174692202560212649279715555699239779947407670896732940924576554888648951338260046775401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ba4e5aada66c65ee
  have hBridge2 : q11EdgeS003G020082P08AtanP4 = N3.frac (529366367113902822953425072548966934645396135245968892181319348918509495266403855521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f7222946341c60b0
  have hBridge3 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29205829341 : Int) * (29205829341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P08AtanDown ^ 2) = (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) := pow_two q11EdgeS003G020082P08AtanDown
  have hBridge10 : (q11EdgeS003G020082P08AtanDown ^ 2) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (529366367113902822953425072548966934645396135245968892181319348918509495266403855521 : Int) * (852980467495616494281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (451539171297272975174692202560212649279715555699239779947407670896732940924576554888648951338260046775401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P08AtanP4 * (q11EdgeS003G020082P08AtanDown ^ 2)) = N3.frac (451539171297272975174692202560212649279715555699239779947407670896732940924576554888648951338260046775401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (451539171297272975174692202560212649279715555699239779947407670896732940924576554888648951338260046775401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (451539171297272975174692202560212649279715555699239779947407670896732940924576554888648951338260046775401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P08AtanP4 * (q11EdgeS003G020082P08AtanDown ^ 2)) = q11EdgeS003G020082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P08AtanDown ^ 2) 4 q11EdgeS003G020082P08AtanP4 q11EdgeS003G020082P08AtanP5 q11EdgeS003G020082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_22cfea70ded5d5cf : q11EdgeS003G020082P08AtanP6 = N3.frac (385154093425731159299890732372632474188037914377386062525036039915229645127894893323500622479886095248678796861418322207981681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanP6_exact : (q11EdgeS003G020082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G020082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G020082P08AtanP6 = N3.frac (385154093425731159299890732372632474188037914377386062525036039915229645127894893323500622479886095248678796861418322207981681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_22cfea70ded5d5cf
  have hBridge2 : q11EdgeS003G020082P08AtanP5 = N3.frac (451539171297272975174692202560212649279715555699239779947407670896732940924576554888648951338260046775401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ba4e5aada66c65ee
  have hBridge3 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29205829341 : Int) * (29205829341 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (852980467495616494281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G020082P08AtanDown ^ 2) = (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanDown) := pow_two q11EdgeS003G020082P08AtanDown
  have hBridge10 : (q11EdgeS003G020082P08AtanDown ^ 2) = N3.frac (852980467495616494281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (451539171297272975174692202560212649279715555699239779947407670896732940924576554888648951338260046775401 : Int) * (852980467495616494281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (385154093425731159299890732372632474188037914377386062525036039915229645127894893323500622479886095248678796861418322207981681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G020082P08AtanP5 * (q11EdgeS003G020082P08AtanDown ^ 2)) = N3.frac (385154093425731159299890732372632474188037914377386062525036039915229645127894893323500622479886095248678796861418322207981681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (385154093425731159299890732372632474188037914377386062525036039915229645127894893323500622479886095248678796861418322207981681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (385154093425731159299890732372632474188037914377386062525036039915229645127894893323500622479886095248678796861418322207981681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G020082P08AtanP5 * (q11EdgeS003G020082P08AtanDown ^ 2)) = q11EdgeS003G020082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G020082P08AtanDown ^ 2) 5 q11EdgeS003G020082P08AtanP5 q11EdgeS003G020082P08AtanP6 q11EdgeS003G020082P08AtanP5_exact hBridge19
def q11EdgeS003G020082P08AtanSeries : QI := ⟨((35093451267683295002461577219116401939187549777986723465508160015147129891521684952234014728356373126779767646239701025692836038305307907941217388499111176447 : Rat) / (385 * 2 ^ 520)), ((35093451268885168194999506030997254965613856821285272843221775878276097694905851668115145189354272021628712116931481513964798634318673706125819126662958487297 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS003G020082P08AtanShifted : QI := ⟨((34220340232859946727758872118185426381398899760017994693534190906973619334701691691023363050230629548872402373402199245473523626053846781126864936657354562795246761439511247 : Rat) / (36716461181640625 * 2 ^ 520)), ((34220340232974566287540983849812999181719938850264661198047201738204177766899361211179037468356354005174676117255428815093486478140780482501767061400219001683590667927174449 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS003G020082P08AtanPositive : QI := ⟨((163740112574380108327612594166130577373232478362828728185609057464125883379978430691458620204292255836591792481016819855079412799292827170550401929869994196123972748586894031 : Rat) / (36716461181640625 * 2 ^ 520)), ((163740112574494727888024833589778157483531056469714707526923771889219731784151633799972800378225880144709095717642785974950921338074316185594578376497941573175082396635512113 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS003G020082P08AtanValue : QI := ⟨((1428552974173 : Rat) / 1099511627776), ((1428552974175 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3384b4422a6400b0 : q11EdgeS003G020082P08AtanSeries.lo = N3.frac (35093451267683295002461577219116401939187549777986723465508160015147129891521684952234014728356373126779767646239701025692836038305307907941217388499111176447) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d3ceba0ee5b3ca8 : q11EdgeS003G020082P08AtanSeries.hi = N3.frac (35093451268885168194999506030997254965613856821285272843221775878276097694905851668115145189354272021628712116931481513964798634318673706125819126662958487297) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanSeries_exact : atser q11EdgeS003G020082P08AtanRatio = q11EdgeS003G020082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G020082P08AtanRatio q11EdgeS003G020082P08AtanDown q11EdgeS003G020082P08AtanUp q11EdgeS003G020082P08AtanH0 q11EdgeS003G020082P08AtanP6 q11EdgeS003G020082P08AtanSeries
    q11EdgeS003G020082P08AtanDown_exact q11EdgeS003G020082P08AtanUp_exact q11EdgeS003G020082P08AtanH0_exact q11EdgeS003G020082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P08AtanDown = N3.frac (29205829341) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G020082P08AtanUp = N3.frac (14602914671) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G020082P08AtanH0 = N3.frac (993932484411626061222359690800502769909251450900968577313298775269244105235197408751342637694990609705771197051343291606437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7aab73122248378a
  have hBridge7 : q11EdgeS003G020082P08AtanP6 = N3.frac (385154093425731159299890732372632474188037914377386062525036039915229645127894893323500622479886095248678796861418322207981681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_22cfea70ded5d5cf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (29205829341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29205829341 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G020082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (29205829341 : Int) * (993932484411626061222359690800502769909251450900968577313298775269244105235197408751342637694990609705771197051343291606437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (29028622516202093540368254982837011574967387932070328960615768320257854663569420186437132981136689357664291803874814589462796759068017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanH0) = N3.frac (29028622516202093540368254982837011574967387932070328960615768320257854663569420186437132981136689357664291803874814589462796759068017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29205829341 : Int) * (385154093425731159299890732372632474188037914377386062525036039915229645127894893323500622479886095248678796861418322207981681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11248744722579474296658693769622608060050422870943507611778158121638661122429290372991559484854821502951783896859789945616863283340302221 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanP6) = N3.frac (11248744722579474296658693769622608060050422870943507611778158121638661122429290372991559484854821502951783896859789945616863283340302221) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11248744722579474296658693769622608060050422870943507611778158121638661122429290372991559484854821502951783896859789945616863283340302221 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (865288055583036484358361059201739081542340220841808277829089086279897009417637720999350729604217038688598761296906918893604867949254017 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanP6) / (13 : Rat)) = N3.frac (865288055583036484358361059201739081542340220841808277829089086279897009417637720999350729604217038688598761296906918893604867949254017) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((29028622516202093540368254982837011574967387932070328960615768320257854663569420186437132981136689357664291803874814589462796759068017 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (865288055583036484358361059201739081542340220841808277829089086279897009417637720999350729604217038688598761296906918893604867949254017 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (35093451267683295002461577219116401939187549777986723465508160015147129891521684952234014728356373126779767646239701025692836038305307907941217388499111176447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanH0) - ((q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanP6) / (13 : Rat))) = N3.frac (35093451267683295002461577219116401939187549777986723465508160015147129891521684952234014728356373126779767646239701025692836038305307907941217388499111176447) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((29028622516202093540368254982837011574967387932070328960615768320257854663569420186437132981136689357664291803874814589462796759068017 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (865288055583036484358361059201739081542340220841808277829089086279897009417637720999350729604217038688598761296906918893604867949254017 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (35093451267683295003127849021915340032143487793572062558295761985195322265450083548669535425607954171949267708034948145483057084503926235489293136820036769537 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanH0) + ((q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanP6) / (13 : Rat))) = N3.frac (35093451267683295003127849021915340032143487793572062558295761985195322265450083548669535425607954171949267708034948145483057084503926235489293136820036769537) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14602914671 : Int) * 1099511627776 - (29205829341 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G020082P08AtanUp - q11EdgeS003G020082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((35093451267683295003127849021915340032143487793572062558295761985195322265450083548669535425607954171949267708034948145483057084503926235489293136820036769537 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (35093451268885168194999506030997254965613856821285272843221775878276097694905851668115145189354272021628712116931481513964798634318673706125819126662958487297 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanH0) + ((q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P08AtanUp - q11EdgeS003G020082P08AtanDown)) = N3.frac (35093451268885168194999506030997254965613856821285272843221775878276097694905851668115145189354272021628712116931481513964798634318673706125819126662958487297) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G020082P08AtanSeries.lo = N3.frac (35093451267683295002461577219116401939187549777986723465508160015147129891521684952234014728356373126779767646239701025692836038305307907941217388499111176447) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3384b4422a6400b0
  have hBridge52 : q11EdgeS003G020082P08AtanSeries.hi = N3.frac (35093451268885168194999506030997254965613856821285272843221775878276097694905851668115145189354272021628712116931481513964798634318673706125819126662958487297) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d3ceba0ee5b3ca8
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (35093451267683295002461577219116401939187549777986723465508160015147129891521684952234014728356373126779767646239701025692836038305307907941217388499111176447 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (35093451267683295002461577219116401939187549777986723465508160015147129891521684952234014728356373126779767646239701025692836038305307907941217388499111176447 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanH0) - ((q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanP6) / (13 : Rat))) = q11EdgeS003G020082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (35093451268885168194999506030997254965613856821285272843221775878276097694905851668115145189354272021628712116931481513964798634318673706125819126662958487297 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (35093451268885168194999506030997254965613856821285272843221775878276097694905851668115145189354272021628712116931481513964798634318673706125819126662958487297 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanH0) + ((q11EdgeS003G020082P08AtanDown * q11EdgeS003G020082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G020082P08AtanUp - q11EdgeS003G020082P08AtanDown)) = q11EdgeS003G020082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_74442793b185e3f8 : q11EdgeS003G020082P08AtanShifted.lo = N3.frac (34220340232859946727758872118185426381398899760017994693534190906973619334701691691023363050230629548872402373402199245473523626053846781126864936657354562795246761439511247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33dd78c3a75afed6 : q11EdgeS003G020082P08AtanShifted.hi = N3.frac (34220340232974566287540983849812999181719938850264661198047201738204177766899361211179037468356354005174676117255428815093486478140780482501767061400219001683590667927174449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanShifted_exact : atanS q11EdgeS003G020082P08AtanReduced = q11EdgeS003G020082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G020082P08AtanReduced q11EdgeS003G020082P08AtanRatio q11EdgeS003G020082P08AtanIndex q11EdgeS003G020082P08AtanSeries q11EdgeS003G020082P08AtanShifted
    q11EdgeS003G020082P08AtanIndex_exact q11EdgeS003G020082P08AtanRatio_exact q11EdgeS003G020082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G020082P08AtanSeries.lo = N3.frac (35093451267683295002461577219116401939187549777986723465508160015147129891521684952234014728356373126779767646239701025692836038305307907941217388499111176447) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3384b4422a6400b0
  have hBridge9 : q11EdgeS003G020082P08AtanSeries.hi = N3.frac (35093451268885168194999506030997254965613856821285272843221775878276097694905851668115145189354272021628712116931481513964798634318673706125819126662958487297) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d3ceba0ee5b3ca8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (35093451267683295002461577219116401939187549777986723465508160015147129891521684952234014728356373126779767646239701025692836038305307907941217388499111176447 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (34220340232859946727758872118185426381398899760017994693534190906973619334701691691023363050230629548872402373402199245473523626053846781126864936657354562795246761439511247 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G020082P08AtanSeries.lo) = N3.frac (34220340232859946727758872118185426381398899760017994693534190906973619334701691691023363050230629548872402373402199245473523626053846781126864936657354562795246761439511247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (35093451268885168194999506030997254965613856821285272843221775878276097694905851668115145189354272021628712116931481513964798634318673706125819126662958487297 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (34220340232974566287540983849812999181719938850264661198047201738204177766899361211179037468356354005174676117255428815093486478140780482501767061400219001683590667927174449 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G020082P08AtanSeries.hi) = N3.frac (34220340232974566287540983849812999181719938850264661198047201738204177766899361211179037468356354005174676117255428815093486478140780482501767061400219001683590667927174449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G020082P08AtanShifted.lo = N3.frac (34220340232859946727758872118185426381398899760017994693534190906973619334701691691023363050230629548872402373402199245473523626053846781126864936657354562795246761439511247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74442793b185e3f8
  have hBridge21 : q11EdgeS003G020082P08AtanShifted.hi = N3.frac (34220340232974566287540983849812999181719938850264661198047201738204177766899361211179037468356354005174676117255428815093486478140780482501767061400219001683590667927174449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33dd78c3a75afed6
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (34220340232859946727758872118185426381398899760017994693534190906973619334701691691023363050230629548872402373402199245473523626053846781126864936657354562795246761439511247 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (34220340232859946727758872118185426381398899760017994693534190906973619334701691691023363050230629548872402373402199245473523626053846781126864936657354562795246761439511247 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G020082P08AtanSeries.lo) = q11EdgeS003G020082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (34220340232974566287540983849812999181719938850264661198047201738204177766899361211179037468356354005174676117255428815093486478140780482501767061400219001683590667927174449 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (34220340232974566287540983849812999181719938850264661198047201738204177766899361211179037468356354005174676117255428815093486478140780482501767061400219001683590667927174449 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G020082P08AtanSeries.hi) = q11EdgeS003G020082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G020082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_93c5ce4b254c4384 : q11EdgeS003G020082P08AtanPositive.lo = N3.frac (163740112574380108327612594166130577373232478362828728185609057464125883379978430691458620204292255836591792481016819855079412799292827170550401929869994196123972748586894031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7501f1a2402aff9b : q11EdgeS003G020082P08AtanPositive.hi = N3.frac (163740112574494727888024833589778157483531056469714707526923771889219731784151633799972800378225880144709095717642785974950921338074316185594578376497941573175082396635512113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G020082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G020082P08AtanPositive_exact : atanP q11EdgeS003G020082P08AtanMagnitude = q11EdgeS003G020082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G020082P08AtanMagnitude q11EdgeS003G020082P08AtanReduced q11EdgeS003G020082P08AtanShifted q11EdgeS003G020082P08AtanPositive
    q11EdgeS003G020082P08AtanReduced_exact q11EdgeS003G020082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P08AtanMagnitude = N3.frac (1412467606626447740519) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (1 : Int) * 393247049725000000000 < (1412467606626447740519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1019220556901447740518 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G020082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G020082P08AtanShifted.lo = N3.frac (34220340232859946727758872118185426381398899760017994693534190906973619334701691691023363050230629548872402373402199245473523626053846781126864936657354562795246761439511247) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74442793b185e3f8
  have hBridge24 : q11EdgeS003G020082P08AtanShifted.hi = N3.frac (34220340232974566287540983849812999181719938850264661198047201738204177766899361211179037468356354005174676117255428815093486478140780482501767061400219001683590667927174449) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33dd78c3a75afed6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (34220340232974566287540983849812999181719938850264661198047201738204177766899361211179037468356354005174676117255428815093486478140780482501767061400219001683590667927174449 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (163740112574380108327612594166130577373232478362828728185609057464125883379978430691458620204292255836591792481016819855079412799292827170550401929869994196123972748586894031 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P08AtanShifted.hi) = N3.frac (163740112574380108327612594166130577373232478362828728185609057464125883379978430691458620204292255836591792481016819855079412799292827170550401929869994196123972748586894031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (34220340232859946727758872118185426381398899760017994693534190906973619334701691691023363050230629548872402373402199245473523626053846781126864936657354562795246761439511247 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (163740112574494727888024833589778157483531056469714707526923771889219731784151633799972800378225880144709095717642785974950921338074316185594578376497941573175082396635512113 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P08AtanShifted.lo) = N3.frac (163740112574494727888024833589778157483531056469714707526923771889219731784151633799972800378225880144709095717642785974950921338074316185594578376497941573175082396635512113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G020082P08AtanPositive.lo = N3.frac (163740112574380108327612594166130577373232478362828728185609057464125883379978430691458620204292255836591792481016819855079412799292827170550401929869994196123972748586894031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93c5ce4b254c4384
  have hBridge46 : q11EdgeS003G020082P08AtanPositive.hi = N3.frac (163740112574494727888024833589778157483531056469714707526923771889219731784151633799972800378225880144709095717642785974950921338074316185594578376497941573175082396635512113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7501f1a2402aff9b
  have hInt47 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (163740112574380108327612594166130577373232478362828728185609057464125883379978430691458620204292255836591792481016819855079412799292827170550401929869994196123972748586894031 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (163740112574380108327612594166130577373232478362828728185609057464125883379978430691458620204292255836591792481016819855079412799292827170550401929869994196123972748586894031 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G020082P08AtanShifted.hi) = q11EdgeS003G020082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (163740112574494727888024833589778157483531056469714707526923771889219731784151633799972800378225880144709095717642785974950921338074316185594578376497941573175082396635512113 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (163740112574494727888024833589778157483531056469714707526923771889219731784151633799972800378225880144709095717642785974950921338074316185594578376497941573175082396635512113 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G020082P08AtanShifted.lo) = q11EdgeS003G020082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G020082P08AtanValue_exact : atanI q11EdgeS003G020082P08AtanArgument = q11EdgeS003G020082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G020082P08AtanArgument q11EdgeS003G020082P08AtanMagnitude q11EdgeS003G020082P08AtanPositive q11EdgeS003G020082P08AtanValue
    q11EdgeS003G020082P08AtanMagnitude_exact q11EdgeS003G020082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P08AtanArgument = N3.frac (1412467606626447740519) (393247049725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393247049725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393247049724999999999 rfl
  have hInt7 : (0 : Int) * 393247049725000000000 ≤ (1412467606626447740519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1412467606626447740519 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G020082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G020082P08AtanPositive.lo = N3.frac (163740112574380108327612594166130577373232478362828728185609057464125883379978430691458620204292255836591792481016819855079412799292827170550401929869994196123972748586894031) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93c5ce4b254c4384
  have hBridge10 : q11EdgeS003G020082P08AtanPositive.hi = N3.frac (163740112574494727888024833589778157483531056469714707526923771889219731784151633799972800378225880144709095717642785974950921338074316185594578376497941573175082396635512113) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7501f1a2402aff9b
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1428552974173 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (163740112574380108327612594166130577373232478362828728185609057464125883379978430691458620204292255836591792481016819855079412799292827170550401929869994196123972748586894031 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 92238603525636490072294853399268966267362333580000222709675471791108705478393888127458430916186011265075828912770745586110136933623900887215235868279018694640659804828205056 rfl
  have hInt13 : (163740112574380108327612594166130577373232478362828728185609057464125883379978430691458620204292255836591792481016819855079412799292827170550401929869994196123972748586894031 : Int) * 1099511627776 < ((1428552974173 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33786934878364971923212949928593601092978385192657771685431245880592445683186082235547467638361298785233308426140317147744727443392686745337912443911957305359340195171794943 rfl
  have hBridge14 : (rdn q11EdgeS003G020082P08AtanPositive.lo) = N3.frac (1428552974173) 1099511627776 := root129_rdn_cert (1428552974173 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1428552974175 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (163740112574494727888024833589778157483531056469714707526923771889219731784151633799972800378225880144709095717642785974950921338074316185594578376497941573175082396635512113 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 92238604565465966364977924509157634587501274808192173750094034556066055599103325584358600358936552868776002102408776292573483064892710635916094351223238567635189131995250687 rfl
  have hInt17 : (163740112574494727888024833589778157483531056469714707526923771889219731784151633799972800378225880144709095717642785974950921338074316185594578376497941573175082396635512113 : Int) * 1099511627776 ≤ (1428552974175 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33786933838535495630529878818704932772839443964465820645012683115635095562476644778647298195610757181533135236502286441281381312123876996637053960967737432364810868004749312 rfl
  have hBridge18 : (rup q11EdgeS003G020082P08AtanPositive.hi) = N3.frac (1428552974175) 1099511627776 := root129_rup_cert (1428552974175 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G020082P08AtanValue.lo = N3.frac (1428552974173) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G020082P08AtanValue.hi = N3.frac (1428552974175) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1428552974173 : Int) * 1099511627776 = (1428552974173 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G020082P08AtanPositive.lo) = q11EdgeS003G020082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1428552974175 : Int) * 1099511627776 = (1428552974175 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G020082P08AtanPositive.hi) = q11EdgeS003G020082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G020082P08 : EV := ⟨⟨((-606587923417 : Rat) / 1099511627776), ((-606587923395 : Rat) / 1099511627776)⟩, ⟨((309678288785 : Rat) / 2199023255552), ((154839144411 : Rat) / 1099511627776)⟩, ⟨((1428552974173 : Rat) / 1099511627776), ((1428552974175 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G020082P08AtU_exact : edge q11EdgeS003G020082P08U q11EdgeS003G020082Y = q11EdgeS003G020082P08 := by
  refine q11Edge082_exact q11EdgeS003G020082P08U q11EdgeS003G020082Y q11EdgeS003G020082P08LogArgument q11EdgeS003G020082P08AtanArgument q11EdgeS003G020082P08LogValue q11EdgeS003G020082P08AtanValue q11EdgeS003G020082P08
    q11EdgeS003G020082P08LogArgument_exact q11EdgeS003G020082P08AtanArgument_exact q11EdgeS003G020082P08LogValue_exact q11EdgeS003G020082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G020082P08U = N3.frac (1412467606626447740519) (1273591196524462405000) := rfl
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
  have hInt18 : (0 : Int) * 1273591196524462405000 ≤ (1412467606626447740519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1412467606626447740519 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G020082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254718239304892481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254718239304892480 rfl
  have hInt22 : (0 : Int) * 254718239304892481 ≤ (78649409945000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78649409945000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G020082P08LogValue.lo = N3.frac (309678288785) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G020082P08LogValue.hi = N3.frac (154839144411) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (309678288785 : Int) * (2199023255552 : Int) = (309678288785 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.lo) = N3.frac (309678288785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (154839144411 : Int) * (1099511627776 : Int) = (154839144411 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.hi) = N3.frac (154839144411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G020082P08AtanValue.lo = N3.frac (1428552974173) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G020082P08AtanValue.hi = N3.frac (1428552974175) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((309678288785 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1889344966767 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1889344966767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1412467606626447740519 : Int) * (-1889344966767 : Int) * (2800656659223590345449731522560000 : Int) = (-2668638563301109935294132294332073 : Int) * 1273591196524462405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2668638563301109935294132294332073) (2800656659223590345449731522560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78649409945000000 : Int) * (1428552974173 : Int) * (4376026030036859914765205504 : Int) = (1755544507716894911726328125 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G020082Y * q11EdgeS003G020082P08AtanValue.lo) = N3.frac (1755544507716894911726328125) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2800656659223590345449731522560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2668638563301109935294132294332073 : Int) * 4376026030036859914765205504 + (1755544507716894911726328125 : Int) * 2800656659223590345449731522560000) * (2800656659223590345449731522560000 : Int) = (-1545090078362297191789282294332073 : Int) * 2800656659223590345449731522560000 * 4376026030036859914765205504 := rfl
  have hBridge57 : ((q11EdgeS003G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P08AtanValue.lo)) = N3.frac (-1545090078362297191789282294332073) (2800656659223590345449731522560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((154839144411 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-944672483365 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.hi) - (1 : Rat)) = N3.frac (-944672483365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1273591196524462405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1412467606626447740519 : Int) * (-944672483365 : Int) * (280065665922359034544973152256000 : Int) = (-266863856324884863384895372793287 : Int) * 1273591196524462405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.hi) - (1 : Rat))) = N3.frac (-266863856324884863384895372793287) (280065665922359034544973152256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254718239304892481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (78649409945000000 : Int) * (1428552974175 : Int) * (4376026030036859914765205504 : Int) = (1755544507719352705787109375 : Int) * 254718239304892481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G020082Y * q11EdgeS003G020082P08AtanValue.hi) = N3.frac (1755544507719352705787109375) (4376026030036859914765205504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4376026030036859914765205504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (280065665922359034544973152256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-266863856324884863384895372793287 : Int) * 4376026030036859914765205504 + (1755544507719352705787109375 : Int) * 280065665922359034544973152256000) * (280065665922359034544973152256000 : Int) = (-154509007830846290214520372793287 : Int) * 280065665922359034544973152256000 * 4376026030036859914765205504 := rfl
  have hBridge77 : ((q11EdgeS003G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P08AtanValue.hi)) = N3.frac (-154509007830846290214520372793287) (280065665922359034544973152256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2800656659223590345449731522560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-606587923417 : Int) * 2800656659223590345449731522560000 ≤ (-1545090078362297191789282294332073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1753505534534881798002564873060352 rfl
  have hInt80 : (-1545090078362297191789282294332073 : Int) * 1099511627776 < ((-606587923417 : Int)+1) * 2800656659223590345449731522560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047151124688708547447166649499647 rfl
  have hBridge81 : (rdn ((q11EdgeS003G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P08AtanValue.lo))) = N3.frac (-606587923417) 1099511627776 := root129_rdn_cert (-606587923417 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (280065665922359034544973152256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-606587923395 : Int)-1) * 280065665922359034544973152256000 < (-154509007830846290214520372793287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 213114312756496876477839245836287 rfl
  have hInt84 : (-154509007830846290214520372793287 : Int) * 1099511627776 ≤ (-606587923395 : Int) * 280065665922359034544973152256000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66951353165862158067133906419712 rfl
  have hBridge85 : (rup ((q11EdgeS003G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P08AtanValue.hi))) = N3.frac (-606587923395) 1099511627776 := root129_rup_cert (-606587923395 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G020082P08.g.lo = N3.frac (-606587923417) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-606587923417 : Int) * 1099511627776 = (-606587923417 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P08AtanValue.lo))) = q11EdgeS003G020082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G020082P08.g.hi = N3.frac (-606587923395) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-606587923395 : Int) * 1099511627776 = (-606587923395 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G020082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G020082Y * q11EdgeS003G020082P08AtanValue.hi))) = q11EdgeS003G020082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G020082P08.l.lo = N3.frac (309678288785) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (309678288785 : Int) * 2199023255552 = (309678288785 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.lo) = q11EdgeS003G020082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G020082P08.l.hi = N3.frac (154839144411) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (154839144411 : Int) * 1099511627776 = (154839144411 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G020082P08LogValue.hi) = q11EdgeS003G020082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G020082P08.a.lo = N3.frac (1428552974173) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1428552974173 : Int) * 1099511627776 = (1428552974173 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G020082P08AtanValue.lo = q11EdgeS003G020082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G020082P08.a.hi = N3.frac (1428552974175) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1428552974175 : Int) * 1099511627776 = (1428552974175 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G020082P08AtanValue.hi = q11EdgeS003G020082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G020082P08_exact : edge (q11EdgeS003G020082X - pinnedEdge 8) q11EdgeS003G020082Y = q11EdgeS003G020082P08 := by
  rw [q11EdgeS003G020082P08U_exact]
  exact q11EdgeS003G020082P08AtU_exact

end Li2Lean.P0.Q11Data
end
